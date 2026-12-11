-- | Introduce scoped type binders, open quantifiers and attach their logical
-- evidence to the Fixpoint constraints that can use it.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Constraint
  ( enterSpecBinder, enterTyVar, enterCoreBinders, coreBinder
  , openForallPair, openTyVar, instantiateForall, instantiateConstructor, instantiateTypes
  , withTypeFacts, scopeTypePremises
  ) where

import Control.Monad (foldM, when)
import Control.Monad.State.Strict (gets, modify')
import Control.Monad.State.Lazy (runState)
import qualified Data.List as L
import qualified Data.HashMap.Strict as M
import qualified Data.HashSet as S
import Data.Maybe (catMaybes, isJust)
import qualified GHC.Core.Coercion as GHC
import qualified GHC.Core.Type as GHC
import qualified GHC.Types.Unique.Set as GHC
import GHC.Types.Var (CoVar)
import qualified Liquid.GHC.API as GHC

import qualified Language.Fixpoint.Types as F
import Language.Fixpoint.Types.Visitor (kvarsExpr)
import Language.Haskell.Liquid.Constraint.Env ((+=), addBind, toListREnv)
import Language.Haskell.Liquid.UX.Config (getConfig, typeToLogic)
import Language.Haskell.Liquid.Constraint.Types
import Language.Haskell.Liquid.Transforms.TypeToLogic
  ( nativeSort, binderKind, binderReft
  , binderSymbol, typeBinderSymbol, specBinding )
import qualified Language.Haskell.Liquid.Transforms.TypeToLogic as TypeToLogic (typeSort)
import Language.Haskell.Liquid.Transforms.TypeToLogic.Encode
  ( EncodingContext(..), runEncode, encodeArgument, encodeEquality )
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation (nativeExpr, typeSortSymbol, isTypeSymbol, isTyConSymbol)
import qualified Language.Haskell.Liquid.Transforms.TypeToLogic.Family as Family
import Language.Haskell.Liquid.Types.Specs (giFamInstEnvs, giSrc, giSpec, gsFamilies, gsName)
import Language.Haskell.Liquid.GHC.Misc (showPpr)
import Language.Haskell.Liquid.Types.Errors (panic)
import Language.Haskell.Liquid.Types.Fresh (fresh)
import Language.Haskell.Liquid.Types.RefType
  ( isValKind, kindToRType, rTyVar, alignTypeBinders, instantiateForallWith, instantiateTyVar
  , rTVar, rVar, typeScope, typeSort, rTypeSort )
import Language.Haskell.Liquid.Types.RType
  ( RTypeBV(..), RTVar(..), SpecRTVar, SpecType, makeRTVar, rTVarLogicName, setRTVarName )

encodingContext :: CGEnv -> EncodingContext
encodingContext env = EncodingContext
  { familyTable = gsFamilies (gsName (giSpec (cgInfo env)))
  , familyEnvs = giFamInstEnvs (giSrc (cgInfo env))
  , symbolInScope = \x -> F.memberSEnv x (feIdEnv (fenv env))
  , shouldSpendFuel = False
  }

useTypeSort :: CG ()
useTypeSort = modify' $ \s -> s { usedTypeSymbols = S.insert typeSortSymbol (usedTypeSymbols s) }

useSymbols :: F.Expr -> CG ()
useSymbols e = modify' $ \s -> s { usedTypeSymbols = usedTypeSymbols s <> Family.querySymbols (F.syms e) }

enabled :: CGEnv -> Bool
enabled = typeToLogic . getConfig

coreBinder :: CGEnv -> GHC.TyVar -> SpecRTVar
coreBinder env v
  | enabled env = setRTVarName (binderSymbol v) (rTVar v)
  | otherwise   = makeRTVar (rTyVar v)

enterTyVar :: CGEnv -> GHC.TyVar -> CG CGEnv
enterTyVar env v
  | enabled env = enterCoreBinders env [v]
  | isValKind k = env += ("varType", F.symbol (GHC.varName v), kindToRType k)
  | otherwise   = pure env
  where k = GHC.tyVarKind v

enterCoreBinders :: CGEnv -> [GHC.Var] -> CG CGEnv
enterCoreBinders env _ | not (enabled env) = pure env
enterCoreBinders env vs = do
  scoped <- foldM enter env (filter GHC.isTyVar vs)
  foldM assumeEvidence scoped (filter GHC.isCoVar vs)
  where
    -- Nat and Symbol binders need a second symbol for nominal equality.
    enter g v = do
      g' <- enterSpecBinder g (coreBinder g v)
      let sort = nativeSort (GHC.tyVarKind v)
      if sort == TypeToLogic.typeSort then pure g' else do
        let p = F.EEq (nativeExpr sort (F.EVar F.vv_)) (F.EVar (binderSymbol v))
        fst <$> addSortedBind g' (typeBinderSymbol v) (F.RR TypeToLogic.typeSort (F.Reft (F.vv_, p)))

enterSpecBinder :: CGEnv -> SpecRTVar -> CG CGEnv
enterSpecBinder outer a = do
  let env = outer { typeBinders = S.insert (ty_var_value a) (typeBinders outer) }
      cfg = getConfig env
  case specBinding cfg a of
    Nothing -> pure env
    Just (x, sort) -> fst <$> addSortedBind env x (binderReft cfg sort)

-- | Add a scoped logical binder that has no Haskell value binding.
addSortedBind :: CGEnv -> F.Symbol -> F.SortedReft -> CG (CGEnv, F.BindId)
addSortedBind env x sr = do
  when (F.sr_sort sr == TypeToLogic.typeSort) useTypeSort
  b@(_, i) <- addBind (getLocation env) x sr
  pure (env { fenv = insertsFEnv (fenv env) [b] }, i)

-- Compare both bodies at the same skolem. Its name must be fresh even
-- for type variables that occur only in the enclosing constraint's sorts.
openForallPair :: CGEnv -> (SpecRTVar, SpecType) -> (SpecRTVar, SpecType) -> CG (CGEnv, SpecType, SpecType)
openForallPair env (a, left) (b, right) = do
  bs <- gets binds
  let active i = let (_, F.RR t ref, _) = F.lookupBindEnv i bs
                 in F.sortSymbols t <> F.exprSortNames (F.reftPred ref)
      fe = fenv env
      sortNames = foldMap active (F.elemsIBindEnv (feBinds fe))
               <> foldMap (F.sortSymbols . snd) (F.toListSEnv (feEnv fe))
      LC constraints = lcs env
      outer = foldMap (typeScope . snd) (toListREnv (renv env) ++ concat constraints)
           <> (typeBinders env, sortNames)
      (v, l, r) = alignTypeBinders outer (ty_var_value a)
                    (Just (ty_var_value a), left) (Just (ty_var_value b), right)
      name = rTVarLogicName (getConfig env)
      binder = (if isJust (name b) then b else a) { ty_var_value = v }
  case name binder of
    Nothing -> do
      scoped <- enterSpecBinder env binder
      pure (scoped, l, r)
    Just _ -> do
      z <- fresh
      scoped <- enterSpecBinder env (setRTVarName z binder)
      let open formal t = maybe t (\x -> F.subst1 t (x, F.EVar z)) (name formal)
      pure (scoped, open a l, open b r)

-- Every coercion can justify a cast in a type argument. Only nominal
-- evidence can supply an equality between the types themselves.
assumeEvidence :: CGEnv -> CoVar -> CG CGEnv
assumeEvidence g v = do
  (scoped, i) <- addSortedBind g (binderSymbol v) (F.trueSortedReft TypeToLogic.typeSort)
  modify' $ \s -> s { pendingEvidence = (i, scoped, GHC.mkCoVarCo v) : pendingEvidence s }
  pure scoped

factReft :: F.Expr -> F.SortedReft
factReft p = F.RR F.boolSort (F.Reft (F.vv_, p))

-- Delay allocating a binder until a constraint can use this equation.
recordFacts :: CGEnv -> GHC.Type -> [F.Expr] -> CG ()
recordFacts env t facts = case traverse lookupCapture evidence of
  Nothing -> pure ()
  Just deps -> mapM_ (record deps) (filter (not . F.isTautoPred) facts)
  where
    -- A cast disappears from the expression, but its kind equation is
    -- valid only where the proof of the cast is in scope.
    evidence = map binderSymbol (GHC.nonDetEltsUniqSet (GHC.coVarsOfType t))
    lookupCapture x = F.lookupSEnv x (feIdEnv (fenv env))
    families = gsFamilies (gsName (giSpec (cgInfo env)))
    operators = Family.definitionGlobals families <> S.fromList (map fst (Family.typeSortedSyms families))
    record :: [F.BindId] -> F.Expr -> CG ()
    record deps p = do
      let names = filter (not . isTyConSymbol) (S.toList (F.syms p `S.difference` operators))
      case traverse lookupCapture names of
        Nothing -> panic (Just (getLocation env)) "Out-of-scope variable in a type encoding equation"
        Just ids -> modify' $ \s -> s { typeFacts = M.insert (cgVar env, L.sort (deps ++ ids), p) (getLocation env) (typeFacts s) }

-- A branch equality is available wherever its coercion is in scope.
-- A defining equation also requires the same enclosing function and
-- every local variable mentioned in the equation.
data FactScope = Branch F.BindId | Definition (Maybe GHC.Var) [F.BindId]

inScope :: FactScope -> FixSubC -> Bool
inScope (Branch i)            c = F.memberIBindEnv i (F.senv c)
inScope (Definition who deps) c = subVar c == who && all (`F.memberIBindEnv` F.senv c) deps

-- PLE learns from the left side of a constraint. For a goal such as
-- a ~~ Maybe Int => F a ~~ Bool, move the premise to this constraint's
-- left side only. Fixpoint has already aligned the two value binders.
scopeTypePremises :: FixSubC -> FixSubC
scopeTypePremises c
  | F.RR t (F.Reft (v, F.PImp p q)) <- F.srhs c
  , F.RR s (F.Reft (u, lhs)) <- F.slhs c
  , u == v
  , any isTypeSymbol (F.syms p)
  , null (kvarsExpr p), null (kvarsExpr q)
  = scopeTypePremises c { F.slhs = F.RR s (F.Reft (u, F.pAnd [lhs, p]))
                        , F.srhs = F.RR t (F.Reft (v, q)) }
  | otherwise = c

-- | Encode a coercion only if a surviving constraint can use it. Return
-- Nothing when there is no evidence to add to the original query.
withTypeFacts :: CGInfo -> Maybe CGInfo
withTypeFacts initial
  | null cs || null facts = Nothing
  | otherwise = Just st { fixCs = map attach cs, typeFacts = M.empty, pendingEvidence = [] }
  where
    cs = fixCs initial
    (facts, st) = runState (catMaybes <$> mapM materialize candidates) initial
    candidates =
      [(Branch i, getLocation g, equality g co) | (i, g, co) <- pendingEvidence initial] ++
      [(Definition who deps, loc, Just p) | ((who, deps, p), loc) <- M.toList (typeFacts initial)]

    equality g co = do
      (eq, ps) <- runEncode (encodingContext g) (encodeEquality co)
      pure (F.pAnd (eq : ps))

    materialize (scope, loc, predicate)
      | any (inScope scope) cs
      , Just p <- predicate
      , not (F.isTautoPred p) = do
          useSymbols p
          x <- fresh
          (_, i) <- addBind loc x (factReft p)
          pure (Just (scope, i))
      | otherwise = pure Nothing

    attach c = F.updateSEnv c $ F.insertsIBindEnv [i | (scope, i) <- facts, inScope scope c]

openTyVar :: CGEnv -> SpecRTVar -> GHC.TyVar -> SpecType -> CG SpecType
openTyVar env a v = instantiateForall env a (GHC.mkTyVarTy v) (rVar v)

instantiateForall :: CGEnv -> SpecRTVar -> GHC.Type -> SpecType -> SpecType -> CG SpecType
instantiateForall env binder t arg = instantiate env binder (arg, sort) logicalArg
  where
    sort = typeSort (emb env) (GHC.expandTypeSynonyms t)
    logicalArg = do
      let binderSort = nativeSort (binderKind binder)
      useTypeSort
      case runEncode (encodingContext env) (encodeArgument binderSort t) of
        Nothing -> panic (Just (getLocation env)) ("Cannot represent the scoped type argument " ++ showPpr t)
        Just (e, facts) -> useSymbols e >> recordFacts env t facts >> pure e

-- The legacy type application rule substitutes the value of a Nat or
-- Symbol after predicate instantiation. Only open the type and sort here.
instantiate :: CGEnv -> SpecRTVar -> (SpecType, F.Sort) -> CG F.Expr -> SpecType -> CG SpecType
instantiate env binder (arg, sort) logicalArg
  | enabled env = instantiateForallWith binder (arg, sort) logicalArg
  | otherwise   = pure . instantiateTyVar (ty_var_value binder) arg sort

-- In a match on Packed 2, ofType keeps only Int for the index. Read
-- the literal from Core to instantiate refinements on the fields.
instantiateConstructor :: CGEnv -> GHC.Type -> SpecType -> [SpecType] -> CG SpecType
instantiateConstructor env scrut body refined = do
  let actuals = maybe [] snd (GHC.splitTyConApp_maybe scrut)
      (paired, extra) = splitAt (length actuals) refined
  opened <- instantiateTypes env body (zip actuals paired)
  foldM openExtra opened extra
  where
    -- Extra structural arguments still have a sort. If a refinement needs
    -- their literal identity, only the original Core type can supply it.
    openExtra (RAllT a t _) r = instantiate env a (r, rTypeSort (emb env) r) missing t
    openExtra _ _ = panic (Just (getLocation env)) "Expected a quantified constructor type"
    missing = panic (Just (getLocation env)) ("Missing logical constructor argument in " ++ showPpr scrut)

instantiateTypes :: CGEnv -> SpecType -> [(GHC.Type, SpecType)] -> CG SpecType
instantiateTypes env = foldM open
  where
    open (RAllT a body _) (ty, arg) = instantiateForall env a ty arg body
    open _ _ = panic (Just (getLocation env)) "Expected a quantified constructor or dictionary type"
