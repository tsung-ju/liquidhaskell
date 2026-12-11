{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Encode GHC types in the scope of a constraint. Each argument or
-- equality has its own fuel and contributes facts only on success.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Encode
  ( EncodingContext(..), Encode, runEncode
  , encodeArgument, encodeEquality, closedKind
  -- Shared with the traversal of reflected family equations.
  , recordRange, recordInjectivity, definitionFact
  ) where

import Control.Applicative (empty, optional)
import Control.Monad (forM_, guard, unless, when, zipWithM)
import Control.Monad.Extra (whenM)
import Control.Monad.RWS.Strict (RWS, asks, get, gets, local, modify', put, runRWS)
import Control.Monad.Writer.Class (MonadWriter, listen)
import Control.Monad.Trans.Maybe (MaybeT, runMaybeT)
import qualified Data.HashMap.Strict as M
import qualified Data.HashSet as S
import Data.List (elemIndex)
import Data.Maybe (fromMaybe, isNothing)
import qualified GHC.Builtin.Types as GHC
import qualified GHC.Builtin.Types.Prim as GHC (alphaTyVar)
import qualified GHC.Core.Coercion as GHC
import qualified GHC.Core.Coercion.Axiom as GHC
import qualified GHC.Core.FamInstEnv as GHC
import qualified GHC.Core.TyCo.FVs as GHC
import qualified GHC.Core.TyCo.Rep as GHC
import qualified GHC.Core.TyCon as GHC
import qualified GHC.Core.Type as GHC
import qualified GHC.Core.Unify as GHC (tcUnifyTyForInjectivity)
import qualified GHC.Types.Unique.Set as GHC
import qualified GHC.Types.Var as GHC (mkFunTyFlag, setTyVarKind)
import qualified GHC.Types.Var.Env as GHC
import qualified GHC.Types.Var.Set as GHC
import qualified Liquid.GHC.API as GHC

import qualified Language.Fixpoint.Types as F
import qualified Language.Fixpoint.Types.Visitor as Vis
import Language.Haskell.Liquid.Measure (bodyPred)
import Language.Haskell.Liquid.Transforms.TypeToLogic
  ( binderSymbol, typeBinderSymbol, nativeSort, nonnegative )
import Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Builtin (builtinFacts, builtinResult, reduceBuiltin)
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( typeSort, sortedSyms, nativeExpr, encodeLiteral, applyFamily, familyInverse, appTy
  , typeSymbol, isTyConSymbol, tyCon, mkType, view, boundVar, forAllTy, typeKind
  , coercionTy, openness, number, ExprList, emit, toExprList )
import Language.Haskell.Liquid.Types.Specs (FamilyLogic(..), FamilyLogicMap(..), emptyFamilyLogicMap)
import Language.Haskell.Liquid.Types.Types (Body, BodyV(..))

data EncodingContext = EncodingContext
  { familyTable :: FamilyLogicMap
  , familyEnvs :: GHC.FamInstEnvs
  , symbolInScope :: F.Symbol -> Bool
  , shouldSpendFuel :: Bool
  }

-- Instantiate view (mkType v) = v only for types built by this query.
-- This also covers types introduced by a GHC reduction or a built-in rule.
withViews :: Encode F.Expr -> Encode F.Expr
withViews action = do
  (result, facts) <- listen action
  st <- get
  put (emptyState (remainingFuel st))
  mapM_ emit (viewFacts st (result : toExprList facts))
  pure result

-- Nat refinements range over nonnegative integers even if no literal
-- is observable. Emit this under the same guard as the originating call.
recordRange :: MonadWriter ExprList m => F.Sort -> F.Expr -> m F.Expr
recordRange F.FInt t = emit (nonnegative (nativeExpr F.FInt t)) >> pure t
recordRange _ t = pure t

-- Give equal results the same inverse at each declared position, even
-- when neither call reduces. GHC counts kind arguments in the same order
-- as the arguments of TyConApp.
recordInjectivity :: MonadWriter ExprList m => GHC.TyCon -> [F.Expr] -> F.Expr -> m ()
recordInjectivity tc xs result = case GHC.tyConInjectivityInfo tc of
  GHC.NotInjective -> pure ()
  GHC.Injective flags ->
    forM_ (zip3 [0..] flags xs) $ \(i, injective, x) ->
      when injective $ emit (F.EEq (familyInverse tc i result) x)

type Fuel = Int

data EncodeState = EncodeState
  { remainingFuel :: !Fuel
  , kindFacts :: !(S.HashSet (F.Expr, F.Expr))
  , scopedViews :: ![F.Expr]
  , proofScopes :: !(S.HashSet F.Expr)
  }

emptyState :: Fuel -> EncodeState
emptyState fuel = EncodeState fuel S.empty [] S.empty

-- With MaybeT on the outside, optional retains the fuel spent and facts
-- emitted before a reduction failed.
type Encode = MaybeT (RWS EncodingContext ExprList EncodeState)

runEncode :: EncodingContext -> Encode a -> Maybe (a, [F.Expr])
runEncode env act = do
  let (result, _, facts) = runRWS (runMaybeT act) env (emptyState 128)
  x <- result
  pure (x, reverse (toExprList facts))

-- Only reduction results spend fuel. Nested reductions share the remaining
-- budget, and exhausting it still lets us traverse the rest of the input.
withFuelLimit :: Encode a -> Encode a
withFuelLimit = local (\env -> env { shouldSpendFuel = True })

-- Count every node in the reduction result, including duplicated arguments.
-- Counting only rewrite steps would allow F a = F (a, a) to grow exponentially.
spendFuel :: Encode ()
spendFuel = whenM (asks shouldSpendFuel) $ do
  remaining <- gets remainingFuel
  guard (remaining > 0)
  modify' (\st -> st { remainingFuel = remaining - 1 })

encodeArgument :: F.Sort -> GHC.Type -> Encode F.Expr
encodeArgument sort t = withViews $ do
  families <- asks (familyLogics . familyTable)
  -- A definition used directly in a refinement needs only its declared
  -- arguments. Arithmetic here adds no equations between types.
  let argument s u
        | s == typeSort = encode u
        | Just rhs <- GHC.coreView u = argument s rhs
        | GHC.TyVarTy a <- u, nativeSort (GHC.tyVarKind a) == s = variable (binderSymbol a)
        | GHC.TyConApp tc ts <- u
        , Just (DefinedFamily formals result (E body)) <- M.lookup tc families
        , length ts == GHC.tyConArity tc, result == s = do
            xs <- zipWithM (argument . snd) formals ts
            pure (F.subst (F.mkSubst (zip (map fst formals) xs)) body)
        | otherwise = nativeExpr s <$> encode u
  argument sort t

-- Nominal evidence also witnesses equality of the endpoint kinds.
-- Requiring eqType on them would discard heterogeneous equalities.
encodeEquality :: GHC.Coercion -> Encode F.Expr
encodeEquality co = do
  guard (GHC.coercionRole co == GHC.Nominal)
  withViews (F.EEq <$> encode (GHC.coercionLKind co) <*> encode (GHC.coercionRKind co))

-- GHC.eqType ignores the cached FunTyFlag. In particular, mkTyCoForAllTy
-- can turn an unused coercion binder into a visible arrow. Recover the
-- flag from the endpoint kinds before splitting the application.
expandType :: GHC.Type -> Maybe GHC.Type
expandType (GHC.FunTy flag mult arg res) = do
  (ak, _) <- GHC.sORTKind_maybe (GHC.typeKind arg)
  (rk, _) <- GHC.sORTKind_maybe (GHC.typeKind res)
  let flag' = GHC.mkFunTyFlag ak rk
  guard (flag /= flag')
  pure (GHC.mkFunTy flag' mult arg res)
expandType t = GHC.coreView t

encode :: GHC.Type -> Encode F.Expr
encode t = do
  spendFuel
  case expandType t of
    Just rhs -> encode rhs
    Nothing -> do
      result <- case t of
        GHC.TyVarTy a -> variable (typeVariable a)
        GHC.LitTy l -> pure (encodeLiteral l)
        -- Extra arguments are matchable applications of the family result.
        GHC.TyConApp tc ts
          | GHC.isTypeFamilyTyCon tc, length ts == GHC.tyConArity tc ->
            encodeFamily sort tc ts
        _ -> encodeStructure t >>= recordRange sort
      recordTypeKind t result
      pure result
  where
    sort = nativeSort (GHC.typeKind t)

-- Visiting a kind must not recursively demand the kind of each of its
-- applications. For example, the kind of FUN itself contains arrows.
recordTypeKind :: GHC.Type -> F.Expr -> Encode ()
recordTypeKind t e = do
  k <- kindForms (GHC.typeKind t) >>= recordForms
  rememberKind e k

rememberKind :: F.Expr -> F.Expr -> Encode ()
rememberKind e k = modify' $ \st -> st { kindFacts = S.insert (e,k) (kindFacts st) }

encodeFamily :: F.Sort -> GHC.TyCon -> [GHC.Type] -> Encode F.Expr
encodeFamily sort tc ts = do
  xs <- mapM encode ts
  families <- asks familyTable
  let call = applyFamily tc xs
  recordInjectivity tc xs call
  reduced <- reduction tc ts encode
  case reduced of
    Just r  -> emit (F.EEq call r)
    Nothing -> mapM_ emit (builtinFacts tc xs call)
  -- A directive describes the original call even when GHC has reduced it.
  -- Otherwise subsequent operations can use the reduct directly.
  let record fact = emit fact >> recordRange sort call
  case M.lookup tc (familyLogics families) of
    Nothing -> recordRange sort (fromMaybe call reduced)
    Just (DefinedFamily formals result body) ->
      record (definitionFact formals result body xs call)
    Just ReflectedFamily { familyFacts = eq } -> do
      recordReflectedKinds
      record (F.eApps (F.EVar (F.eqName eq)) xs)

-- A reflected result may introduce an operator that was absent from the
-- arguments. PLE also needs its closed kind when reducing under a binder.
recordReflectedKinds :: Encode ()
recordReflectedKinds = do
  kinds <- asks (typeKindFacts . familyTable)
  mapM_ (emit . F.EVar . F.eqName) kinds

variable :: F.Symbol -> Encode F.Expr
variable x = do
  inScope <- asks symbolInScope
  guard (inScope x)
  pure (F.EVar x)

typeVariable :: GHC.Var -> F.Symbol
typeVariable a
  | nativeSort (GHC.tyVarKind a) == typeSort = binderSymbol a
  | otherwise                               = typeBinderSymbol a

-- GRefl relates a cast to its operand at nominal role. The kind at
-- the use site still comes from the original type.
encodeStructure :: GHC.Type -> Encode F.Expr
encodeStructure (GHC.CastTy t _) = encode t
encodeStructure t@(GHC.CoercionTy _) = coercionTy <$> encode (GHC.typeKind t)
encodeStructure t@GHC.ForAllTy{} = do
  forms <- scopedType RecordKinds [] t
  pure (forms Original)
encodeStructure t | Just (f,a) <- GHC.splitAppTyNoView_maybe t = appTy <$> encode f <*> encode a
encodeStructure (GHC.TyConApp tc [])
  | GHC.isGenerativeTyCon tc GHC.Nominal = pure (tyCon tc)
encodeStructure _ = empty

recordForms :: (Form -> F.Expr) -> Encode F.Expr
recordForms forms = do
  let original  = forms Original
      reduced   = forms Reduced
      reflected = forms Reflected
  unless (original == reduced) (emit (F.EEq original reduced))
  unless (reduced == reflected) $ do
    recordReflectedKinds
    emit (F.EEq reduced reflected)
  pure original

reduction :: GHC.TyCon -> [GHC.Type] -> (GHC.Type -> Encode a) -> Encode (Maybe a)
reduction tc ts visit = do
  envs <- asks familyEnvs
  remaining <- gets remainingFuel
  if remaining == 0 then pure Nothing else
    case GHC.reduceTyFamApp_maybe envs GHC.Nominal tc args of
      Just (GHC.Reduction co rhs) | valid co -> optional (withFuelLimit (visit rhs))
      _ -> pure Nothing
  where
    args = map reduceBuiltin ts
    valid (GHC.AxiomCo (GHC.BranchedAxiom ax i) _) =
      case GHC.coAxBranchIncomps (GHC.coAxiomNthBranch ax i) of
        [] -> True
        earlier -> checkApartness tc args (map GHC.coAxBranchLHS earlier)
    valid _ = True

-- GHC's ordinary unifier can use @F x ~ F Int@ to bind @x@ to @Int@
-- in a later comparison even if @F@ ignores its argument. Recheck the
-- exclusion with GHC's unifier for injectivity, which skips those bindings.
checkApartness :: GHC.TyCon -> [GHC.Type] -> [[GHC.Type]] -> Bool
checkApartness tc args patterns =
  rigidBinders (types ++ map GHC.varType (GHC.nonDetEltsUniqSet vars)) && all apart patterns
  where
    types = args ++ concat patterns
    vars = GHC.tyCoVarsOfTypes types
    -- The unifier takes two types of the same kind. Applying one fresh
    -- variable to each list keeps all arguments in a single comparison.
    scope = GHC.mkInScopeSet vars
    kind = GHC.mkTyConKind (GHC.tyConBinders tc) GHC.liftedTypeKind
    f = GHC.uniqAway scope (GHC.setTyVarKind GHC.alphaTyVar kind)
    app = GHC.mkAppTys (GHC.mkTyVarTy f)
    unify = GHC.tcUnifyTyForInjectivity True (GHC.extendInScopeSet scope f) (app args)
    apart = isNothing . unify . app

-- GHC also compares the kinds of operators in applications. A forall
-- can occur in the kind of a variable or type constructor, even when
-- both arguments appear monomorphic. Visit each declaration once.
rigidBinders :: [GHC.Type] -> Bool
rigidBinders = check GHC.emptyUniqSet
  where
    check seen types = all (preservesBoundVars GHC.emptyVarSet) types &&
      (GHC.isEmptyUniqSet new || check (GHC.unionUniqSets seen new) kinds)
      where
        new = GHC.tyConsOfTypes types `GHC.minusUniqSet` seen
        kinds = map GHC.tyConKind (GHC.nonDetEltsUniqSet new)

-- In @forall a. Maybe (F p a)@, the occurrence of @a@ can disappear
-- when @p@ is instantiated. It cannot establish that @a@ would escape.
preservesBoundVars :: GHC.VarSet -> GHC.Type -> Bool
preservesBoundVars bound t
  | Just u <- GHC.coreView t = independent t && visit u
  | GHC.ForAllTy (GHC.Bndr v _) body <- t =
      visit (GHC.varType v) && preservesBoundVars (GHC.extendVarSet bound v) body
  | GHC.TyConApp tc ts <- t = (GHC.isGenerativeTyCon tc GHC.Nominal || independent t) && all visit ts
  | GHC.AppTy f a <- t = visit f && visit a
  | GHC.FunTy _ m a b <- t = visit m && visit a && visit b
  | GHC.CastTy u co <- t = GHC.disjointVarSet bound (GHC.tyCoVarsOfCo co) && visit u
  | GHC.CoercionTy{} <- t = independent t
  | otherwise = True
  where
    visit = preservesBoundVars bound
    independent u = GHC.disjointVarSet bound (GHC.tyCoVarsOfType u)

-- Keep GHC's reductions available even when PLE is off. PLE can revisit
-- the calls GHC left stuck after learning more about the free variables.
data Form = Original | Reduced | Reflected

kindForms :: GHC.Kind -> Encode (Form -> F.Expr)
kindForms = scopedType InKind []

-- A reflected equation needs the original kind, before family reductions.
closedKind :: GHC.Kind -> Maybe F.Expr
closedKind k = do
  guard (GHC.noFreeVarsOfTypes [k])
  (forms, _) <- runEncode env (kindForms k)
  pure (forms Original)
  where
    env = EncodingContext emptyFamilyLogicMap (GHC.emptyFamInstEnv, GHC.emptyFamInstEnv) (const False) False

-- Read each operator kind with the same binders as the application.
-- Suppress further kind lookups while encoding a kind itself.
data KindMode = RecordKinds | InKind

scopedType :: KindMode -> [GHC.Var] -> GHC.Type -> Encode (Form -> F.Expr)
scopedType mode bound t
  | Just rhs <- expandType t = visit rhs
  | GHC.TyVarTy a <- t = case elemIndex a bound of
      -- The same index in two telescopes can stand for functions of
      -- different kinds. A family may distinguish them in its body.
      Just i -> do
        k <- scopedType InKind bound (GHC.varType a)
        let forms form = boundVar i (k form)
        case mode of
          RecordKinds -> rememberKind (forms Reflected) (k Reflected)
          InKind -> pure ()
        scoped forms
      Nothing -> do
        x <- variable (typeVariable a)
        case mode of
          RecordKinds -> closed x
          InKind -> pure ()
        operator x
  | GHC.LitTy l <- t = scoped (const (encodeLiteral l))
  | GHC.CastTy u _ <- t = visit u
  | GHC.CoercionTy _ <- t = do
      p <- visit (GHC.typeKind t)
      scoped (coercionTy . p)
  -- GHC turns an unused coercion binder into an arrow. After proof
  -- erasure both forms must agree. The body can rely on the bound
  -- evidence, so never export its kinds or reductions from this scope.
  | GHC.ForAllTy (GHC.Bndr v _) body <- t, GHC.isCoVar v = do
      let arrow = GHC.mkFunctionType GHC.manyDataConTy (GHC.varType v) body
      forms <- scopedType InKind bound arrow
      let e = forms Original
      modify' (\st -> st { proofScopes = S.insert e (proofScopes st) })
      pure (const e)
  | GHC.ForAllTy (GHC.Bndr v vis) body <- t = do
      k <- visit (GHC.varType v)
      let (v', body') = freshBinder bound v body
      b <- spendFuel >> scopedType mode (v' : bound) body'
      scoped $ \form -> forAllTy vis (k form) (b form)
  | Just (f, a) <- GHC.splitAppTyNoView_maybe t = do
      h <- visit f
      x <- visit a
      constructed (\form -> appTy (h form) (x form)) >>= scoped
  | GHC.TyConApp tc ts <- t
  , GHC.isTypeFamilyTyCon tc = do
      args <- mapM visit ts
      rhs <- reduction tc ts visit
      def <- asks (M.lookup tc . familyLogics . familyTable)
      case (mode, rhs, def) of
        (RecordKinds, Nothing, Just ReflectedFamily {familyScopedFacts = Just eq}) ->
          emit (F.eApps (F.EVar (F.eqName eq)) (map ($ Reflected) args))
        _ -> pure ()
      let call Reflected | Just ReflectedFamily { familyReduction = eq } <- def = F.eApps (F.EVar (F.eqName eq))
          call Reflected = builtinResult tc
          call _ = applyFamily tc
          forms form = case (form, rhs) of
            (Original, _) -> applyFamily tc (map ($ Original) args)
            (_, Just r)   -> r form
            _             -> call form (map ($ form) args)
      case mode of
        RecordKinds -> do
          e <- recordForms forms
          recordInjectivity tc (map ($ Original) args) e
          -- A family can drop a bound argument. It cannot introduce a
          -- dependency on a binder absent from all its arguments.
          let free = GHC.tyCoVarsOfType t
          unless (any (`GHC.elemVarSet` free) bound) (closed e)
          constructed (const e)
        InKind -> pure forms
  | GHC.TyConApp tc [] <- t, GHC.isGenerativeTyCon tc GHC.Nominal =
      operator (tyCon tc) >>= scoped
  | otherwise = empty
  where
    visit u = spendFuel >> scopedType mode bound u
    closed e = emit (F.EEq (openness e) (number 0))
    scoped forms = do
      case mode of
        RecordKinds -> modify' (\st -> st { scopedViews = forms Original : scopedViews st })
        InKind -> pure ()
      pure forms
    operator e = case mode of
      RecordKinds -> recordTypeKind t e >> pure (const e)
      InKind -> pure (const e)
    constructed forms = do
      case mode of
        RecordKinds -> do
          k <- scopedType InKind bound (GHC.typeKind t)
          rememberKind (forms Reflected) (k Reflected)
        InKind -> pure ()
      pure forms

-- Instantiate at the declared sorts. A polymorphic parameter still denotes
-- a type even if it is instantiated with a Nat at the call site.
definitionFact :: [(F.Symbol, F.Sort)] -> F.Sort -> Body -> [F.Expr] -> F.Expr -> F.Expr
definitionFact formals result body args output =
  bodyPred (nativeExpr result output) (F.subst (F.mkSubst (zipWith bind formals args)) body)
  where bind (x,s) t = (x, nativeExpr s t)

-- The kind of a binder refers to the outer scope. If the binder reuses
-- a Unique, looking up its kind in the body must still find the outer variable.
freshBinder :: [GHC.Var] -> GHC.Var -> GHC.Type -> (GHC.Var, GHC.Type)
freshBinder bound v body
  | elem v bound = (v', GHC.substTyWith [v] [GHC.mkTyVarTy v'] body)
  | otherwise = (v, body)
  where
    scope = GHC.unionVarSet (GHC.tyCoVarsOfType body) (GHC.mkVarSet bound)
    v' = GHC.uniqAway (GHC.mkInScopeSet scope) v

-- recordFacts uses free variables to determine the scope of an equation.
-- Share nested types only when they have the same dependencies.
viewFacts :: EncodeState -> [F.Expr] -> [F.Expr]
viewFacts st expressions = map (uncurry share) (M.toList groups)
  where
    kinds = S.toList (kindFacts st)
    -- Kind comparisons may need the body of a forall, for example
    -- to tell forall k. k -> Type from forall k. Type -> Type.
    nodes = M.fromListWith (++) [(dependencies v, [v]) | v <- ordinary ++ kindViews ++ binderViews, visible v]
    binderViews = [v | F.EApp _ v <- reverse (scopedViews st)]
    underBinder = S.fromList binderViews
    ordinary = concatMap (Vis.fold (views RecordKinds) True []) expressions
    kindViews = concatMap (Vis.fold (views InKind) True []) (S.toList (S.fromList (map snd kinds)))
    -- A closed kind adds no dependencies. Its equation must share the
    -- same let as the type, or each lookup repeats the whole application.
    globals = S.fromList (map fst sortedSyms)
    dependencies t = S.filter (not . isTyConSymbol) (F.syms t `S.difference` globals)
    byScope = M.fromListWith (++) [(dependencies x <> dependencies k, [(x,k)]) | (x,k) <- kinds]
    groups = M.union nodes (M.map (const []) byScope)
    views mode = Vis.Visitor (inScope mode) (const id) collect

    -- Erasing a cast can leave an application that only type checks
    -- under its coercion binder. Skip that subtree and any enclosing
    -- projection that would expose it, including in kinds.
    hidden = proofScopes st
    visible v = S.null hidden || not (any (`S.member` hidden) (Vis.eapps v))
    inScope _ False _ = False
    inScope _ _ F.ELet{}   = False
    inScope _ _ F.ELam{}   = False
    inScope _ _ F.PAll{}   = False
    inScope _ _ F.PExist{} = False
    inScope _ _ e | not (S.null hidden), S.member e hidden = False
    inScope RecordKinds _ (F.EApp (F.EVar op) v)
      | op == typeSymbol "mkType" = fst (F.splitEApp v) /= F.EVar (typeSymbol "ForAllTy")
    inScope _ _ _ = True

    collect True (F.EApp (F.EVar op) v)
      | op == typeSymbol "mkType", fst (F.splitEApp v) /= F.EVar (typeSymbol "view") = [v]
    collect _ _ = []

    law v = F.EEq (view (mkType v)) v
    share scope [v] | not (M.member scope byScope), not (S.member v underBinder) = law v
    share scope vs = go (M.lookupDefault [] scope byScope) scope M.empty [] (reverse vs)
    go ks _ names ps [] =
      let ref x = M.lookupDefault x x names
      in F.pAnd (ps ++ [F.EEq (typeKind (ref x)) (ref k) | (x,k) <- ks])
    go ks used names ps (v:vs)
      | M.member (mkType v) names = go ks used names ps vs
      | otherwise = F.ELet x (mkType rhs) $
          go ks used' (M.insert (mkType v) var names) (F.EEq (view var) rhs : bounds ++ ps) vs
      where
        rhs = F.eApps con (map ref args)
        (con, args) = F.splitEApp v
        bounds | S.member v underBinder = scopeBounds var con (map ref args)
               | otherwise = []
        ref t = M.lookupDefault t t names
        (used', x) = F.freshInNS (F.intSymbol (typeSymbol "type") (M.size names)) used
        var = F.EVar x

-- An application must have room for both children. A forall supplies
-- one more binder to its body, but its kind is in the enclosing scope.
scopeBounds :: F.Expr -> F.Expr -> [F.Expr] -> [F.Expr]
scopeBounds t con args
  | con == ctor "BoundVar", [i,_] <- args = [F.PAtom F.Gt depth i]
  | con == ctor "ForAllTy", [_,k,b] <- args =
      [fits k, F.PAtom F.Le (openness b) (F.EBin F.Plus depth (number 1))]
  | con == ctor "AppTy" = map fits args
  | otherwise = []
  where
    ctor = F.EVar . typeSymbol
    depth = openness t
    fits u = F.PAtom F.Le (openness u) depth
