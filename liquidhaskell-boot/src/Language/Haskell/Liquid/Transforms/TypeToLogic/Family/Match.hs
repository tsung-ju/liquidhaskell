{-# LANGUAGE OverloadedStrings #-}

-- | Match family patterns and select an equation for PLE. Built-in
-- rewrites and reflected equations share the same pattern matcher.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Match
  ( Result, FamilyEquation(..), MatchConditions(..), matchPatterns, compileMatches
  , atom, capture, apartEquations, selectEquation ) where

import Control.Monad (unless, zipWithM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (get, put, runStateT)
import Data.Bifunctor (first)
import Data.Maybe (isJust)
import qualified Data.HashMap.Strict as M
import qualified Data.HashSet as S
import qualified GHC.Builtin.Types.Prim as G
import qualified GHC.Core.TyCo.Rep as G
import qualified GHC.Core.TyCon as G
import qualified GHC.Core.Type as G
import qualified GHC.Types.Var as G (isVisibleFunArg)
import qualified Liquid.GHC.API as G

import Language.Fixpoint.Smt.Theories (arrSelectM)
import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.GHC.Misc () -- Hashable Var
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( appTy, appTyFun, appTyArg, binderType, forAllTyBody, boundIndex, openness, encodeLiteral, hasView
  , isAppTy, isForAllTy, isBoundVar, isCoercionTy, number, typeKind
  , funTyFlags, isFunTy, isAnyFunTy
  , typeSort, typeSymbol, tyCon, isTyCon, tyConSymbol, uniqueExpr )

type Result = Either String

data FamilyEquation = FamilyEquation
  { equationLhs :: [G.Type]
  , equationRhs :: G.Type
  , incompatibleLhs :: [[G.Type]]
  }

variableHead :: G.Type -> Bool
variableHead = isJust . G.getTyVar_maybe . fst . G.splitAppTys

-- A match lets the RHS use the variables bound by the pattern. Apartness
-- rules out a match even after further substitution. Both conditions can
-- be false when a family application is stuck.
data MatchConditions = MatchConditions { matches :: F.Expr, apart :: F.Expr }

allOf :: [MatchConditions] -> MatchConditions
allOf conditions = MatchConditions (F.pAnd (map matches conditions)) (F.pOr (map apart conditions))

-- Selectors and repeated variables can establish apartness only after
-- the enclosing pattern has matched.
andThen :: MatchConditions -> MatchConditions -> MatchConditions
outer `andThen` inner = MatchConditions
  { matches = F.pAnd [matches outer, matches inner]
  , apart   = F.pOr [apart outer, F.pAnd [matches outer, apart inner]]
  }

atom :: G.Type -> Result F.Expr
atom (G.LitTy l) = pure (encodeLiteral l)
atom (G.TyConApp tc []) | G.isGenerativeTyCon tc G.Nominal = pure (tyCon tc)
atom t = Left ("unsupported family pattern or expression: " ++ G.showPprUnsafe t)

isNonApp, domain :: F.Expr -> F.Expr
isNonApp x = F.pAnd [hasView x, F.PNot (isAppTy x), F.PNot (isBoundVar x)]
domain = appTyArg . appTyFun . typeKind . appTyFun

matchAtom :: F.Expr -> F.Expr -> MatchConditions
matchAtom x y = MatchConditions eq (F.pOr [F.pAnd [isNonApp x, F.PNot eq], isAppTy x])
  where eq = F.EEq x y

-- GHC.Core.Unify.unify_ty returns MaybeApart for TYPE versus CONSTRAINT
-- without comparing their runtime representations. Matching still requires
-- the actual constructor, as does nominal equality.
isTYPE, isCONSTRAINT :: F.Expr -> F.Expr
isTYPE = isTyCon G.tYPETyCon
isCONSTRAINT = isTyCon G.cONSTRAINTTyCon

typeVsConstraint :: F.Expr -> F.Expr -> F.Expr
typeVsConstraint x y = F.pOr [opposite x y, opposite y x]
  where opposite t u = F.pAnd [isTYPE t, isCONSTRAINT u]

-- GHC's tcSplitAppTyNoView_maybe stops at a constraint arrow.
canSplitApp :: F.Expr -> F.Expr
canSplitApp x = F.PNot (F.pOr [isFunTy flag x | flag <- funTyFlags, not (G.isVisibleFunArg flag)])

-- GHC.Core.Unify leaves two different arrow heads undecided.
canCompareApps :: F.Expr -> F.Expr -> F.Expr
canCompareApps x y = F.pOr (F.PNot (isAnyFunTy x) : F.PNot (isAnyFunTy y) : map same funTyFlags)
  where
    same flag = F.pAnd [isFunTy flag x, isFunTy flag y]

apartName, depthName, nearestName :: F.Symbol
apartName   = typeSymbol "apart"
depthName   = typeSymbol "boundMismatchDepth"
nearestName = typeSymbol "nearestMismatch"

-- Two occurrences of a pattern variable can disagree arbitrarily far
-- down their spines. Fall through only on a rigid mismatch. In particular
-- a disequality between two stuck calls does not establish apartness.
apartEquations :: [F.Equation]
apartEquations =
  [ F.mkEquation apartName args body F.boolSort
  , F.mkEquation depthName args depth F.FInt
  , F.mkEquation nearestName [(left, F.FInt), (right, F.FInt)] (nearest x y) F.FInt
  ]
  where
    left = typeSymbol "left"
    right = typeSymbol "right"
    args = [(left, typeSort), (right, typeSort)]
    x = F.EVar left
    y = F.EVar right
    different = F.PNot (F.EEq x y)
    bothApps = F.pAnd [ isAppTy x, isAppTy y, different
                      , F.PNot (typeVsConstraint (appTyFun x) (appTyFun y))
                      , canCompareApps x y ]
    bothForAlls = F.pAnd [isForAllTy x, isForAllTy y, different]
    -- Distinct propositions can coincide after substitution. GHC ignores
    -- the proofs themselves when comparing coercion arguments.
    bothCoercions = F.pAnd [isCoercionTy x, isCoercionTy y]
    descend name accessor = F.eApps (F.EVar name) [accessor x, accessor y]
    mismatch = descend apartName
    required = descend depthName
    -- Compare both bodies at the same binder depth. Visibility alone
    -- does not establish apartness in GHC.Core.Unify.unify_ty.
    body = F.EIte bothApps (F.pOr [mismatch appTyFun, mismatch appTyArg]) $
           F.EIte bothForAlls (F.pOr [ mismatch binderType, mismatch forAllTyBody
                                     , F.EEq (required forAllTyBody) one ]) $
           F.pOr [ F.pAnd [isNonApp x, isNonApp y, different, F.PNot bothCoercions, F.PNot (typeVsConstraint x y)]
                 , F.pAnd [isNonApp x, isAppTy y]
                 , F.pAnd [isNonApp y, isAppTy x]
                 ]

    -- GHC.Core.Unify fixes only the binders opened by this comparison.
    -- Compute the least number of enclosing foralls needed to witness a
    -- mismatch, or zero if none suffice. Passing a growing depth to a
    -- recursive call would hide repeated pairs from PLE on cyclic types.
    zero = number 0
    one = number 1
    depth = F.EIte bothApps (combine (required appTyFun) (required appTyArg)) $
            F.EIte bothForAlls (combine (required binderType) (under (required forAllTyBody))) $
            combine (boundDepth x y) (boundDepth y x)
    -- Once this comparison opens binder i, no substitution for an
    -- older variable can capture it. A term needing at most i binders
    -- is independent of it, even if the term has no visible constructor.
    boundDepth v t = F.EIte (F.pAnd [isBoundVar v, F.PAtom F.Le zero i, F.pOr [other, outside]])
                            (F.EBin F.Plus i one) zero
      where
        i = boundIndex v
        other = F.pAnd [hasView t, F.PNot (F.pAnd [isBoundVar t, F.EEq i (boundIndex t)])]
        outside = F.pAnd [F.PAtom F.Le (openness t) i, F.PAtom F.Lt i (openness v)]
    under n = F.EIte (F.PAtom F.Le n one) n (F.EBin F.Minus n one)
    -- Combine the results in a separate equation so PLE can unfold both
    -- comparisons without deciding a guard that depends on either result.
    combine a b = F.eApps (F.EVar nearestName) [a, b]
    nearest a b =
      F.EIte (F.pOr [F.EEq a one, F.EEq b one]) one $
      F.EIte (F.pOr [F.EEq a zero, F.pAnd [F.PAtom F.Lt zero b, F.PAtom F.Lt b a]]) b a

-- In Same x x, comparing Either t t with Either Int Bool forces t to
-- become both Int and Bool. No single pair of children conflicts. Ask
-- whether one assignment can satisfy the entire pattern at once.
jointMismatch :: [F.Expr] -> [G.Type] -> Result (Maybe F.Expr)
jointMismatch args ts
  | independent = pure Nothing
  | otherwise = do
      tests <- zipWithM (fits 0 . image) args ts
      pure (Just (F.PAll tables (F.PNot (F.pAnd (observe : tests)))))
  where
    leaves t rest
      | Just u <- G.coreView t = leaves u rest
      | Just (l, r) <- G.tcSplitAppTyNoView_maybe t = leaves l (leaves r rest)
      | otherwise = t : rest
    allLeaves = foldr leaves [] ts
    variables = [v | G.TyVarTy v <- allLeaves]
    isApp = isJust . G.tcSplitAppTyNoView_maybe . G.coreFullView
    -- A single rigid leaf can conflict with an application. For example,
    -- the two arguments of Shape Int (f x) cannot be equal.
    independent = length variables == S.size (S.fromList variables) &&
                  case filter (not . G.isTyVarTy) allLeaves of
                    [] -> True
                    x : xs -> not (any isApp ts) && all (G.eqType x) xs

    tables = (typeSymbol "slots", F.arraySort F.FInt typeSort) :
             (typeSymbol "ordinary", F.arraySort typeSort F.boolSort) :
             [(typeSymbol name, F.arraySort typeSort typeSort) | name <- ["image", "leftChild", "rightChild"]]
    at name x = F.eApps (F.EVar arrSelectM) [F.EVar (typeSymbol name), x]
    -- Only atoms are fixed by every substitution. A qualified type or
    -- the proposition of a coercion can contain free variables.
    -- Use the same key for TYPE and CONSTRAINT, as in GHC.Core.RoughMap.
    -- The joint test can use their shared head but cannot require their
    -- representations to agree. The ordinary matcher checks equal heads.
    typeHead = tyCon G.tYPETyCon
    image x = F.EIte (rigid x) (F.EIte (isCONSTRAINT x) typeHead x) (at "image" x)
    rigid x = F.pAnd [isNonApp x, F.PNot (isForAllTy x), F.PNot (isCoercionTy x)]

    -- A hypothetical application may still have no view in this model.
    canBeApp x = F.pOr [F.PNot (hasView x), isAppTy x]

    fits depth node t
      | Just u <- G.coreView t = fits depth node u
      | G.TyVarTy v <- t = pure (F.EEq node (at "slots" (uniqueExpr v)))
      | G.isTYPEorCONSTRAINT t = pure (F.pAnd [canBeApp node, F.EEq (at "leftChild" node) typeHead])
      | G.TyConApp tc [] <- t, tc == G.cONSTRAINTTyCon = pure (F.EEq node typeHead)
      | Just (l, r) <- G.tcSplitAppTyNoView_maybe t = do
          left <- fits (depth + 1) (at "leftChild" here) l
          right <- fits (depth + 1) (at "rightChild" here) r
          pure (F.ELet name node (F.pAnd [canBeApp here, left, right]))
      | otherwise = F.EEq node <$> atom t
      where
        name = nodeName depth
        here = F.EVar name

    nodeName :: Int -> F.Symbol
    nodeName = F.intSymbol (typeSymbol "node")

    f = F.EVar (typeSymbol "operator")
    a = F.EVar (typeSymbol "operand")
    operands = [(typeSymbol "operator", typeSort), (typeSymbol "operand", typeSort)]

    -- Keep the projections in both the premise and the image so the solver
    -- can match on existing applications. The let prevents PLE from reducing
    -- them even when f and a are arbitrary quantified operands.
    observe = F.PAll operands (F.ELet name (appTy f a) (F.PImp known retains))
      where
        name = nodeName 0
        t = F.EVar name
        known = F.pAnd [isAppTy t, F.EEq (appTyFun t) f, F.EEq (appTyArg t) a, ordinary f]
        -- Follow ordinary heads, including FUN, one application at a time.
        -- Leave the other arrows opaque here. Comparing different arrows
        -- must not exclude a branch, even if their arguments differ.
        ordinary u = F.pOr [at "ordinary" u, F.pAnd [isNonApp u, F.PNot (constraintArrow u)]]
        constraintArrow u = F.pOr [isTyCon (G.funTyFlagTyCon flag) u | flag <- funTyFlags, flag /= G.FTF_T_T]
        node = at "image" t
        retains = F.pAnd [ at "ordinary" t
                         , canBeApp node
                         , F.EEq (at "leftChild" node) (image (appTyFun t))
                         , F.pOr [ isTYPE f, isCONSTRAINT f
                                 , F.EEq (at "rightChild" node) (image (appTyArg t)) ] ]

-- Keep a quantified test behind its own PLE guard. Otherwise partial
-- evaluation of a recursive comparison can leave the quantifiers in
-- every later solver query. Share the test across later equations.
compileMatches :: (G.Kind -> Maybe F.Expr) -> G.TyCon -> [(F.Symbol, F.Sort)] -> [FamilyEquation]
               -> Result ([(M.HashMap G.TyVar F.Expr, F.Expr)], [F.Equation])
compileMatches closedKind tc params equations = do
  (tests, checks) <- runStateT (traverse branch equations) M.empty
  pure (tests, M.elems checks)
  where
    args = map (F.EVar . fst) params
    prefix = tyConSymbol "exclude" tc

    -- A single equation is a universal equality. Instantiating f in F (f x)
    -- only needs the Core application, even if the operator is stuck.
    -- With competing equations we must respect GHC's typechecker split.
    split = case equations of
      [_] -> CoreSplit
      _   -> TcSplit

    branch eq = do
      (bindings, conditions) <- lift (matchWith (FamilyPattern split closedKind) args (equationLhs eq))
      excluded <- traverse exclude (incompatibleLhs eq)
      pure (bindings, F.pAnd (matches conditions : excluded))

    exclude ts = do
      (_, conditions) <- lift (matchPatterns closedKind args ts)
      joint <- lift (jointMismatch args ts)
      case joint of
        Nothing -> pure (apart conditions)
        Just conflict -> do
          -- The quantified test forgets application kinds. If even the
          -- unannotated pattern already matches, the test cannot refute it.
          (_, plain) <- lift (matchWith JointPattern args ts)
          checks <- get
          let name = F.intSymbol prefix (M.size checks)
              guard = F.EIte (matches plain) F.PFalse (F.EIte conflict F.PTrue F.PFalse)
              eq = F.mkEquation name params guard F.boolSort
              check = M.lookupDefault eq guard checks
          put (M.insert guard check checks)
          pure (F.pOr [apart conditions, F.eApps (F.EVar (F.eqName check)) args])

matchPatterns :: (G.Kind -> Maybe F.Expr) -> [F.Expr] -> [G.Type]
              -> Result (M.HashMap G.TyVar F.Expr, MatchConditions)
matchPatterns closedKind = matchWith (FamilyPattern TcSplit closedKind)

data Split = CoreSplit | TcSplit
data Pattern = FamilyPattern Split (G.Kind -> Maybe F.Expr) | JointPattern

matchWith :: Pattern -> [F.Expr] -> [G.Type] -> Result (M.HashMap G.TyVar F.Expr, MatchConditions)
matchWith patternMode args ts = do
  unless (length ts == length args) $ Left "family equation arity mismatch"
  (shape, captures) <- matchMany (zipWith (\t x -> match 0 x x t) ts args)
  let (bindings, repeats) = foldl' bind (M.empty, []) captures
  pure (bindings, shape `andThen` allOf repeats)
  where
    equality x y = MatchConditions (F.EEq x y) (F.eApps (F.EVar apartName) [x, y])

    bind (bs, repeats) (a,x) = case M.lookup a bs of
      Just y  -> (bs, equality x y : repeats)
      Nothing -> (M.insert a x bs, repeats)

    matchMany tests = do
      (conditions, captures) <- unzip <$> sequence tests
      pure (allOf conditions, concat captures)

    -- Share the subject of each nested application. Repeating the full
    -- path at every node makes the guard quadratic in the pattern depth.
    -- Captures escape these lets, so they still need the path from the root.
    match depth path subject t
      | Just u <- G.coreView t = match depth path subject u
      | G.TyVarTy a <- t = pure (MatchConditions F.PTrue F.PFalse, [(a,path)])
      | Just (f,a) <- G.tcSplitAppTyNoView_maybe t = case subject of
          F.EVar _ -> matchApp subject f a
          _        -> first bindSubject <$> matchApp (F.EVar name) f a
      | otherwise = do
          y <- atom t
          let check = matchAtom subject y
              excludes other = check { apart = F.pAnd [apart check, F.PNot (isTyCon other subject)] }
          case t of
            G.TyConApp tc [] | tc == G.tYPETyCon       -> pure (excludes G.cONSTRAINTTyCon, [])
                             | tc == G.cONSTRAINTTyCon -> pure (excludes G.tYPETyCon, [])
            _ -> pure (check, [])
      where
        name = F.intSymbol (typeSymbol "subject") (depth :: Int)
        bindSubject (MatchConditions yes no) =
          MatchConditions (F.ELet name subject yes) (F.ELet name subject no)

        matchApp x f a = do
          let shape = MatchConditions (isAppTy x) (isNonApp x)
              split = case patternMode of
                FamilyPattern TcSplit _ -> MatchConditions (canSplitApp x) F.PFalse
                _ -> MatchConditions F.PTrue F.PFalse
              child accessor = match (depth + 1) (accessor path) (accessor x)
              operands = [child appTyFun f, child appTyArg a]
              descend test = first ((shape `andThen` split `andThen` test) `andThen`)
              kf = typeKind (appTyFun x)
              -- For a well-kinded application the operator takes either
              -- a visible argument or a forall instantiation. A visible
              -- arrow k -> r has the shape AppTy (AppTy head k) r.
              arrow = F.pAnd [isAppTy kf, isAppTy (appTyFun kf)]
              forallTy = isForAllTy kf
          case patternMode of
            JointPattern -> first (shape `andThen`) <$> matchMany operands
            FamilyPattern _ closedKind
              | not (variableHead f) -> do
                  unless (maybe False (flip G.isGenerativeTyCon G.Nominal . fst) (G.splitTyConApp_maybe t)) $
                    Left "non-generative head in family pattern"
                  if G.isTYPEorCONSTRAINT t
                    then do
                      (headTest, bs) <- child appTyFun f
                      (repTest, vs) <- child appTyArg a
                      pure (shape `andThen` (headTest `andThen` repTest), bs ++ vs)
                    else do
                      let compatible = case t of
                            G.FunTy flag _ _ _ -> F.pOr [F.PNot (isAnyFunTy x), isFunTy flag x]
                            _ -> F.PTrue
                      first ((shape `andThen` MatchConditions compatible F.PFalse) `andThen`) <$> matchMany operands
              | Just (flag, mult, k, _) <- G.splitFunTy_maybe (G.typeKind f)
              , G.isVisibleFunArg flag, G.isManyTy mult ->
                  descend (MatchConditions arrow forallTy) <$> matchMany (child domain k : operands)
              -- Instantiating forall k. k -> Type at Type gives the
              -- same result kind as instantiating forall k. Type -> Type.
              -- Compare the operator kinds before accepting the former.
              | G.isForAllTy (G.typeKind f) -> do
                  let test = MatchConditions forallTy arrow
                  check <- case G.getTyVar_maybe f of
                    Nothing -> pure test
                    Just u | Just k <- closedKind (G.varType u) -> pure (test `andThen` equality kf k)
                    _ -> Left "unsupported polymorphic kind in family pattern"
                  descend check <$> matchMany operands
              | otherwise -> Left "unsupported application kind in family pattern"

capture :: M.HashMap G.TyVar F.Expr -> G.TyVar -> Result F.Expr
capture bs a = maybe (Left "unbound variable in family RHS") Right (M.lookup a bs)

-- PLE waits at the first undecided guard. Any enabled equation suffices
-- to unfold the call, since its guard excludes incompatible predecessors.
-- For example, n + 0 reduces even if we cannot decide whether n is zero.
selectEquation :: F.Expr -> [(F.Expr, F.Expr)] -> F.Expr
selectEquation fallback [] = fallback
selectEquation fallback [(rhs, p)] = select rhs p fallback
selectEquation fallback branches =
  select (foldr (uncurry select) fallback branches) (F.pOr (map snd branches)) fallback

select :: F.Expr -> F.Expr -> F.Expr -> F.Expr
select rhs p next | p == F.PTrue = rhs
                  | otherwise    = F.EIte p rhs next
