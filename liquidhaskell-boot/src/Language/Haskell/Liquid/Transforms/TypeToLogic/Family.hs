{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TupleSections #-}

-- | Compile visible GHC family axioms in the consuming module. Only the
-- directive (with its resolved GHC Name) is stored in an interface.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Family
  ( compileFamilies, typeSortedSyms, definitionGlobals, familySymbols, makeAxioms
  , querySymbols, makeDeclarations ) where

import Control.Monad (foldM, forM, unless, when, zipWithM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Writer.Strict (WriterT, runWriterT, tell)
import Data.Bifunctor (first)
import qualified Data.HashMap.Strict as M
import qualified Data.HashSet as S
import Data.Maybe (maybeToList)
import qualified GHC.Core.Coercion.Axiom as G
import qualified GHC.Core.FamInstEnv as G
import qualified GHC.Core.TyCo.FVs as G
import qualified GHC.Core.TyCo.Rep as G
import qualified GHC.Core.TyCon as G
import qualified GHC.Core.Type as G
import qualified GHC.Types.Unique.Set as G
import qualified Liquid.GHC.API as G

import Language.Fixpoint.Smt.Theories (theorySymbols)
import qualified Language.Fixpoint.Types as F
import Language.Fixpoint.SortCheck (checkSortExpr)
import Language.Haskell.Liquid.Transforms.TypeToLogic (nativeSort)
import Language.Haskell.Liquid.Transforms.TypeToLogic.Encode
  ( recordRange, recordInjectivity, definitionFact, closedKind )
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( typeSort, typeSortSymbol, typeViewDecl, tyConNames, viewMeasure, ExprList, emit, toExprList
  , applyFamily, appTy, coercionTy, typeKind, tyCon, typeSymbol, tyConSymbol, isTyConSymbol )
import qualified Language.Haskell.Liquid.Transforms.TypeToLogic.Representation as Representation (sortedSyms)
import Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Builtin
  ( builtinFamilyLaw, builtinFacts, builtinResult
  , builtinEquations, reduceBuiltin )
import Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Match
  ( Result, FamilyEquation(..), compileMatches
  , atom, capture, selectEquation )
import Language.Haskell.Liquid.Measure (bodyPred)
import Language.Haskell.Liquid.GHC.Misc (sourcePosSrcSpan)
import Language.Haskell.Liquid.Types.Errors (TError(ErrOther))
import Language.Haskell.Liquid.Types.Names (LHName)
import Language.Haskell.Liquid.Types.Specs (FamilyDirective(..), FamilyLogic(..), FamilyLogicMap(..))
import Language.Haskell.Liquid.Types.Types (Error, BodyV(..))
import Language.Haskell.Liquid.UX.Config (Config, adtFlag, smtsolver)
import Text.PrettyPrint.HughesPJ (text, (<+>))

type FamilyDirectiveMap = M.HashMap G.TyCon FamilyDirective

familyFactsName :: G.TyCon -> F.Symbol
familyFactsName = tyConSymbol "facts"

familyReductionName :: G.TyCon -> F.Symbol
familyReductionName = tyConSymbol "reduce"

scopedFactsName :: G.TyCon -> F.Symbol
scopedFactsName = tyConSymbol "scopedFacts"

typeSortedSyms :: FamilyLogicMap -> [(F.Symbol, F.Sort)]
typeSortedSyms fs = [(F.eqName e, eqSort e) | e <- equations] ++ Representation.sortedSyms
  where
    equations = reflectedEquations fs ++ builtinEquations
    eqSort e  = F.mkFFunc 0 (map snd (F.eqArgs e) ++ [F.eqSort e])

definitionGlobals :: FamilyLogicMap -> S.HashSet F.Symbol
definitionGlobals fs = stringOps <> S.unions
  [ F.syms body `S.difference` S.fromList (map fst args)
  | DefinedFamily args _ body <- M.elems (familyLogics fs) ]
  where
    stringOps = S.fromList ["concatString", "strLt", "strFromCode", "strToCode", "strLen", "subString"]

familySymbols :: FamilyLogicMap -> S.HashSet F.Symbol
familySymbols fs = case reflectedEquations fs of
  []  -> S.empty
  eqs -> S.insert typeSortSymbol (querySymbols (foldMap (F.syms . F.eqBody) eqs))

reflectedEquations :: FamilyLogicMap -> [F.Equation]
reflectedEquations fs = maybeToList (typeKindFacts fs) ++ concatMap equations (M.elems (familyLogics fs))
  where
    equations (ReflectedFamily facts reduction scoped checks) = facts : reduction : maybeToList scoped ++ checks
    equations DefinedFamily{} = []

-- Keep the constructors used by the query and follow calls to built-ins.
-- The body of a built-in can mention additional constructors or equations.
querySymbols :: S.HashSet F.Symbol -> S.HashSet F.Symbol
querySymbols = collect S.empty . S.toList
  where
    collect seen [] = seen
    collect seen (x:xs)
      | S.member x seen = collect seen xs
      | Just deps <- M.lookup x builtinDependencies = collect (S.insert x seen) (deps ++ xs)
      | isTyConSymbol x = collect (S.insert x seen) xs
      | otherwise = collect seen xs

builtinDependencies :: M.HashMap F.Symbol [F.Symbol]
builtinDependencies = M.fromList [(F.eqName e, S.toList (F.syms (F.eqBody e))) | e <- builtinEquations]

-- Sort checking needs the full signature before we know which symbols
-- reach Fixpoint. Return the constants and datatype to add to the query
-- and the symbols that can now be dropped.
makeDeclarations :: S.HashSet F.Symbol -> (F.SEnv F.Sort, [F.DataDecl], [F.Symbol])
makeDeclarations used
  | typeSortSymbol `S.member` used = (tyConNames used, [typeViewDecl], unused)
  | otherwise                      = (mempty, [], map fst Representation.sortedSyms ++ unused)
  where
    unused = S.toList (M.keysSet builtinDependencies `S.difference` used)

-- Only family equations introduce new types during PLE.
makeAxioms :: S.HashSet F.Symbol -> FamilyLogicMap -> ([F.Equation], [F.Rewrite])
makeAxioms used fs = case reflectedEquations fs ++ builtins of
  []  -> ([], [])
  eqs -> (eqs, [viewMeasure])
  where
    builtins
      | S.null used = []
      | otherwise   = filter ((`S.member` used) . F.eqName) builtinEquations

canonicalDirective :: FamilyDirective -> FamilyDirective
canonicalDirective ReflectFamily = ReflectFamily
canonicalDirective (DefineFamily xs body) = DefineFamily ys (R result predicate)
  where
    ys = zipWith (\i _ -> F.intSymbol "lq##formal" i) [0 :: Int ..] xs
    args = F.mkSubst (zip xs (map F.EVar ys))
    result = "lq##result"
    predicate = bodyPred (F.EVar result) (F.subst args body)

compileFamilies :: (F.Located LHName -> Either [Error] G.TyCon) -> Config
                -> [F.DataDecl] -> G.FamInstEnvs
                -> [(F.Located LHName, FamilyDirective)] -> Either [Error] FamilyLogicMap
compileFamilies resolve cfg ds envs specified = do
  resolved <- forM specified $ \(l, d) -> do
    tc <- resolve l
    pure (tc <$ l, d)
  first report $ do
    table <- foldM insert M.empty resolved
    -- Built-ins compute on literals and use GHC's symbolic rewrites.
    -- A total arithmetic law on projected values is a stronger assumption.
    let directives = snd <$> table
        equations = M.mapMaybeWithKey (\tc d -> case d of
          ReflectFamily -> familyEquations envs tc
          DefineFamily{} -> Nothing) directives
        scoped = familiesWithScopedFacts equations
        compile tc d = first (maybe (F.dummyLoc tc) fst (M.lookup tc table),) $
          compileFamily globals scoped (M.lookup tc equations) directives tc d
    FamilyLogicMap (typeKindEquation (concat (M.elems equations))) <$> M.traverseWithKey compile directives
  where
    report (l, msg) = [ErrOther (sourcePosSrcSpan (F.loc l)) (F.pprint (F.val l) <+> text msg)]
    globals = fmap F.tsSort (maybe mempty theorySymbols (smtsolver cfg) <> theorySymbols adts)
    adts = if adtFlag cfg then ds else []
    insert m (l, d) = case M.lookup (F.val l) m of
      Just (_, prior) | canonicalDirective prior /= canonicalDirective d ->
        Left (l, "conflicting family directives")
      _ -> Right (M.insert (F.val l) (l,d) m)

-- A reflected RHS can introduce a generative type constructor. Its kind
-- is independent of the selected branch, even when its arguments are captures.
-- Share the closed facts by name across all ordinary and quantified calls.
typeKindEquation :: [FamilyEquation] -> Maybe F.Equation
typeKindEquation equations
  | null facts = Nothing
  | otherwise  = Just (F.mkEquation (typeSymbol "typeKinds") [] (F.pAnd facts) F.boolSort)
  where
    operators = G.unionManyUniqSets (map (G.tyConsOfType . equationRhs) equations)
    facts = [ F.EEq (typeKind (tyCon c)) k
            | c <- G.nonDetEltsUniqSet operators
            , G.isGenerativeTyCon c G.Nominal, G.isPiTy (G.tyConKind c)
            , Just k <- [closedKind (G.tyConKind c)] ]

-- Captures already have their kinds at the call site. Partial applications
-- and stuck family results can first appear when PLE instantiates the RHS.
needsKind :: G.Type -> Bool
needsKind f = case G.coreFullView f of
  G.TyConApp c [] | G.isGenerativeTyCon c G.Nominal -> False
  G.TyVarTy{} -> False
  _ -> True

-- Under a forall, a reflected RHS can introduce an operator whose kind
-- we need or a call to an injective family. Propagate these facts through
-- the families that call it, under the same guards as the reductions.
familiesWithScopedFacts :: M.HashMap G.TyCon [FamilyEquation] -> S.HashSet G.TyCon
familiesWithScopedFacts equations = go S.empty
  where
    go known
      | more == known = known
      | otherwise = go more
      where more = M.keysSet (M.filter (any (needs known . equationRhs)) equations)
    needs known t
      | Just u <- G.coreView t = needs known u
      | G.CastTy u _ <- t = needs known u
      | G.CoercionTy _ <- t = needs known (G.typeKind t)
      | Just (f, a) <- G.splitAppTyNoView_maybe t = needsKind f || needs known a
      | G.TyConApp c ts <- t, G.isTypeFamilyTyCon c =
          G.tyConInjectivityInfo c /= G.NotInjective || S.member c known || any (needs known) ts
      | otherwise = False

compileFamily :: F.SEnv F.Sort -> S.HashSet G.TyCon -> Maybe [FamilyEquation] -> FamilyDirectiveMap
              -> G.TyCon -> FamilyDirective -> Result FamilyLogic
compileFamily globals scoped visible defs tc directive = do
  unless (G.isTypeFamilyTyCon tc) $ Left "expected a type synonym family"
  case builtinFamilyLaw tc of
    Just law | canonicalDirective directive /= canonicalDirective law ->
      Left "family directive disagrees with the built-in GHC arithmetic law"
    _ -> pure ()
  case directive of
    DefineFamily xs body -> do
      unless (length xs == length sorts && S.size (S.fromList xs) == length xs) $
        Left "define family needs one distinct binder per family argument"
      let args = zip xs sorts
          scope = foldr (uncurry F.insertSEnv) globals args
          check env s e = unless (checkSortExpr F.dummySpan env e == Just s) $
            Left "ill-sorted family definition"
      case body of
        E e -> check scope result e
        P p -> check scope result p
        R v p -> do
          when (v `elem` xs) $ Left "family result binder shadows an argument"
          check (F.insertSEnv v result scope) F.boolSort p
      pure (DefinedFamily args result body)
    ReflectFamily -> do
      equations <- maybe (Left "no visible family equations to reflect") Right visible
      let args = zip (map (F.intSymbol (typeSymbol "param")) [0 :: Int ..]) (map (const typeSort) sorts)
          xs = map (F.EVar . fst) args
      (matches, checks) <- compileMatches closedKind tc args equations
      branches <- reverse <$> zipWithM (compileEquation scoped defs tc xs) matches equations
      let select fallback project = selectEquation fallback (map (first project) branches)
          facts = F.mkEquation (familyFactsName tc) args (select F.PTrue branchFacts) F.boolSort
          resultTy = F.mkEquation (familyReductionName tc) args (select (applyFamily tc xs) branchType) typeSort
          scopedFacts
            | S.member tc scoped = Just (F.mkEquation (scopedFactsName tc) args (select F.PTrue branchScopedFacts) F.boolSort)
            | otherwise = Nothing
      pure (ReflectedFamily facts resultTy scopedFacts checks)
  where
    sorts = argumentSorts tc
    result = nativeSort (G.tyConResKind tc)

-- An open family may have zero visible instances. A closed family without
-- an accessible axiom has no equation table to reflect.
familyEquations :: G.FamInstEnvs -> G.TyCon -> Maybe [FamilyEquation]
familyEquations envs tc
  | Just ax <- G.isClosedSynFamilyTyConWithAxiom_maybe tc =
      Just [FamilyEquation (G.cab_lhs b) (G.cab_rhs b) (map G.cab_lhs (G.cab_incomps b))
           | b <- G.fromBranches (G.coAxiomBranches ax)]
  | G.isOpenTypeFamilyTyCon tc =
      Just [FamilyEquation (G.fi_tys i) (G.fi_rhs i) [] | i <- G.familyInstances envs tc]
  | otherwise = Nothing

argumentSorts :: G.TyCon -> [F.Sort]
argumentSorts = map (nativeSort . G.varType) . G.tyConTyVars

data Branch = Branch { branchFacts :: F.Expr, branchType :: F.Expr, branchScopedFacts :: F.Expr }

-- GHC forbids a family equation from introducing a forall around a
-- capture. An argument may itself contain binders, but PLE substitutes
-- it at the same depth, so its bound indices need no adjustment.
data Scope = Ordinary | UnderForall | InKind
  deriving Eq

-- A family equation justifies both the type reduction and the facts about
-- calls in its RHS. Keep them under the same guard, since selectors on a
-- nonmatching argument need not even denote a type of the expected kind.
compileEquation :: S.HashSet G.TyCon -> FamilyDirectiveMap -> G.TyCon -> [F.Expr]
                -> (M.HashMap G.TyVar F.Expr, F.Expr) -> FamilyEquation -> Result (Branch, F.Expr)
compileEquation scoped defs tc args (bindings, guard) eq = do
  (rhs, facts) <- runWriterT (term bindings Ordinary (equationRhs eq))
  (result, scopedFacts) <- runWriterT (term bindings UnderForall (equationRhs eq))
  let reduction = F.EEq (applyFamily tc args) rhs
      branch = Branch (F.pAnd (reduction : toExprList facts)) result (F.pAnd (toExprList scopedFacts))
  pure (branch, guard)
  where
    term :: M.HashMap G.TyVar F.Expr -> Scope -> G.Type -> WriterT ExprList Result F.Expr
    term bs scope t
      | Just u <- G.coreView t = visit u
      | G.CastTy u _ <- t = visit u
      | G.CoercionTy _ <- t = coercionTy <$> visit (G.typeKind t)
      | G.TyVarTy a <- t = lift (capture bs a)
      | Just (f, a) <- G.splitAppTyNoView_maybe t = do
          h <- visit f
          -- The kind itself may start with a forall. Do not follow
          -- kinds recursively, since the kind of FUN contains arrows.
          when (scope /= InKind && needsKind f) $ do
            let k = G.typeKind f
            kind <- maybe (term bs InKind k) pure (closedKind k)
            emit (F.EEq (typeKind h) kind)
          appTy h <$> visit a
      | G.TyConApp c ts <- t, G.isTypeFamilyTyCon c = case scope of
          Ordinary -> do
            xs <- traverse visit ts
            let output = applyFamily c xs
            recordInjectivity c xs output
            mapM_ emit (builtinFacts c xs output)
            case M.lookup c defs of
              Just ReflectFamily -> emit (F.eApps (F.EVar (familyFactsName c)) xs)
              Just (DefineFamily names body) -> do
                let formals = zip names (argumentSorts c)
                    result = nativeSort (G.tyConResKind c)
                emit (definitionFact formals result body xs output)
              Nothing -> pure ()
            recordRange (nativeSort (G.typeKind t)) output
          -- Fold built-ins before visiting their operands. In a chain of
          -- n + 0 reductions each result is already one of the operands.
          _ | Just _ <- G.isBuiltInSynFamTyCon_maybe c
            , Just (G.Reduction _ u) <- G.reduceTyFamApp_maybe (G.emptyFamInstEnv, G.emptyFamInstEnv) G.Nominal c (map reduceBuiltin ts)
            , Right (rhs, facts) <- runWriterT (visit u) -> do
                tell facts
                when (scope == UnderForall && G.tyConInjectivityInfo c /= G.NotInjective) $ do
                  xs <- traverse visit ts
                  recordInjectivity c xs rhs
                pure rhs
            | otherwise -> do
                xs <- traverse visit ts
                result <- case M.lookup c defs of
                  Just ReflectFamily -> do
                    when (scope == UnderForall && S.member c scoped) $
                      emit (F.eApps (F.EVar (scopedFactsName c)) xs)
                    pure (F.eApps (F.EVar (familyReductionName c)) xs)
                  _ -> pure (builtinResult c xs)
                when (scope == UnderForall) $ recordInjectivity c xs result
                pure result
      | otherwise = lift (atom t)
      where
        visit = term bs scope
