module TypeToLogicGHCTests (typeToLogicGHCTests) where

import Control.Monad (forM_)
import Data.Functor.Identity (runIdentity)
import Data.List (isSuffixOf)
import Data.Maybe (isJust)
import GHC.Exts (fromList)
import qualified GHC.Core.Coercion as G
import qualified GHC.Builtin.Types as G
import qualified GHC.Builtin.Types.Literals as G
import qualified GHC.Core.FamInstEnv as G
import qualified GHC.Core.Predicate as G
import qualified GHC.Core.Type as G
import qualified GHC.Core.TyCo.Compare as G
import qualified GHC.Core.TyCo.Rep as G (TyLit(NumTyLit), Type(CoercionTy))
import qualified GHC.Core.TyCo.Subst as G
import qualified GHC.Core.TyCon as G
import qualified GHC.Types.Name as G
import qualified GHC.Types.SrcLoc as G
import qualified GHC.Types.Unique as G
import qualified GHC.Types.Var as G
import qualified GHC.Types.Var.Env as G
import qualified GHC.Unit.Module as G
import qualified Language.Fixpoint.Types as F
import qualified Language.Fixpoint.Types.Config as FC
import qualified Language.Fixpoint.Types.Visitor as Visitor
import Language.Haskell.Liquid.Constraint.ToFixpoint (fixConfig)
import Language.Haskell.Liquid.GHC.Misc (showPpr)
import qualified Language.Haskell.Liquid.Transforms.TypeToLogic as Logic
import Language.Haskell.Liquid.Transforms.TypeToLogic.Encode
  ( EncodingContext(..), encodeArgument, encodeEquality, runEncode )
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( appTy, applyFamily, boundVar, coercionTy, typeKind, encodeLiteral, tyCon, tyConNames, typeSymbol, view )
import Language.Haskell.Liquid.Types.RefType (alignTypeBinders, instantiateForallWith, ofType, rTVar, toType, typeSort)
import Language.Haskell.Liquid.Types.RType (RTyVar(..), SpecType)
import Language.Haskell.Liquid.Types.Specs (emptyFamilyLogicMap)
import qualified Language.Haskell.Liquid.UX.CmdLine as CmdLine
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit

-- Several distinct Core variables deliberately have the same spelling.
tv :: Int -> String -> G.Kind -> G.TyVar
tv n name = G.mkTyVar (G.mkSystemName (G.mkUnique 'L' (fromIntegral n)) (G.mkTyVarOcc name))

typeToLogicGHCTests :: TestTree
typeToLogicGHCTests = testGroup "Type to logic"
  [ testCase "type-to-logic tells PLE to skip repeated calls without enabling PLE" $ do
      let check flags expected =
            CmdLine.withPragmas CmdLine.defConfig (map F.dummyLoc flags) $ \cfg -> do
              let fp = fixConfig "Test.hs" cfg
              FC.pleSkipRepeatedCalls fp @?= expected
              FC.rewriteAxioms fp @?= False
      FC.pleSkipRepeatedCalls FC.defConfig @?= False
      check [] False
      check ["--type-to-logic"] True
  , testCase "substitution under nested foralls agrees with GHC up to alpha-renaming" $
      forM_ [x, y] $ \formal ->
        forM_ [vx, vy, vz, G.intTy, list vy] $ \actual ->
          forM_ bodies (agree formal actual)
  , testCase "a higher-kinded formal can instantiate to a constructor or skolem" $
      forM_ [G.mkTyConTy G.maybeTyCon, G.mkTyConTy G.listTyCon, G.mkTyVarTy g] $ \actual ->
        forM_ [G.mkAppTy (G.mkTyVarTy f) vx, forall_ g (G.mkAppTy (G.mkTyVarTy f) vy)] $
          agree f actual
  , testCase "reabstracting aligned bodies preserves both original GHC types" $
      forM_ [x, y] $ \a -> forM_ [x, y] $ \b ->
        forM_ [vx, vy, forall_ y vx, list vy] $ \l ->
          forM_ [vx, vy, forall_ x vy, G.mkVisFunTyMany vy vx] $ \r ->
            forM_ [[], [a, z]] $ \ambient -> do
              let (RTV w, left, right) = alignTypeBinders (fromList (map RTV ambient), mempty) (RTV a)
                    (Just (RTV a), ofType l :: SpecType) (Just (RTV b), ofType r)
              assertBool "ambient variables stay free" (w `notElem` ambient)
              assertBool "left modulo alpha" (G.eqType (forall_ w (toType False left)) (forall_ a l))
              assertBool "right modulo alpha" (G.eqType (forall_ w (toType False right)) (forall_ b r))
  , testCase "substitution reaches dependent binder kinds" $ do
      let k = tv 6 "k" ty
          a = tv 7 "a" (G.mkTyVarTy k)
          h = tv 8 "h" (G.mkVisFunTyMany (G.mkTyVarTy k) ty)
          body = forall_ h (forall_ a (G.mkAppTy (G.mkTyVarTy h) (G.mkTyVarTy a)))
      agree k G.boolTy body
  , testCase "ordinary applications, binders and visibility agree with GHC.eqType" $ do
      let types = [vx, vy, G.mkTyConTy G.maybeTyCon, G.mkTyConApp G.maybeTyCon [vx], list vx,
                   forall_ x vx, forall_ y vy, G.mkSpecForAllTy x vx, G.mkInfForAllTy y vy,
                   forall_ x (forall_ y vx), forall_ x (forall_ y vy), forall_ x (forall_ z vz)]
      forM_ types $ \a -> forM_ types $ \b ->
        checkEquality a b
  , testCase "type constructor names distinguish units, tuple kinds and promotions" $ do
      let mkT unit i =
            let mdl = G.mkModule (G.stringToUnit unit) (G.mkModuleName "M")
                name = G.mkExternalName (G.mkUnique 'L' i) mdl (G.mkTcOcc "T") G.noSrcSpan
            in G.mkPrimTyCon name [] ty []
          promoted = G.promotedTrueDataCon
          unitName = G.unitString (G.moduleUnit (G.nameModule (G.tyConName promoted)))
          tcs = [mkT "first" 0, mkT "second" 1, G.pairTyCon, G.cTupleTyCon 2, promoted]
          used = foldMap (F.syms . tyCon) tcs
          names = map fst (F.toListSEnv (tyConNames used))
      length names @?= length tcs
      forM_ ["first:M.T", "second:M.T", "'" ++ unitName ++ ":" ++ F.symbolString (F.symbol promoted)] $ \name ->
        assertBool name (any (isSuffixOf name . F.symbolString) names)
  , testCase "all four arrows agree with their Core application spines" $ do
      let constraint = G.mkTyConApp G.eqTyCon [ty, G.intTy, G.intTy]
          endpoints = [G.intTy, constraint]
      forM_ endpoints $ \arg -> forM_ endpoints $ \res -> do
        let t = G.mkFunctionType G.manyDataConTy arg res
            (op, result) = G.splitAppTy t
        assertBool "GHC can reconstruct the arrow" (G.eqType t (G.mkAppTy op result))
        assertBool "the arrow is in scope" (isJust (shape t))
        shape t @?= (appTy <$> shape op <*> shape result)
  , testCase "lookup under a reused unique finds the innermost binder" $ do
      let scoped v = fmap fst . runEncode ctx . encodeArgument Logic.typeSort $
                       forall_ x (forall_ v (G.mkTyVarTy v))
      assertBool "the binder is in scope" (isJust (scoped x))
      scoped x @?= scoped y
      -- A shared TyVarTy node can refer to different binders on the two sides.
      assertBool "outer and inner binders differ"
        (shape (forall_ x (forall_ y vx)) /= shape (forall_ y (forall_ x vx)))
  , testCase "a dependent binder kind still refers to the outer variable after shadowing" $ do
      let r = tv 6 "r" G.runtimeRepTy
          a i = tv i "a" (G.mkTYPEapp (G.mkTyVarTy r))
          body i = G.mkVisFunTyMany (G.mkTyVarTy (a i)) G.intTy
          scoped i = G.mkSpecForAllTy r (G.mkSpecForAllTy (a i) (body i))
      assertBool "the types differ only by alpha-renaming" (G.eqType (scoped 6) (scoped 7))
      assertBool "the shadowed type is closed" (isJust (runEncode ctx (encodeArgument Logic.typeSort (scoped 6))))
      shape (scoped 6) @?= shape (scoped 7)
  , testCase "Type and Constraint agree with their expansions and have distinct heads" $ do
      checkEquality ty (G.coreFullView ty)
      checkEquality G.constraintKind (G.coreFullView G.constraintKind)
      checkEquality ty G.constraintKind
  , testCase "only nominal evidence relates types across kinds" $ do
      let k = tv 6 "k" ty
          a = G.mkTyVarTy (tv 7 "a" (G.mkTyVarTy k))
          co = G.mkCoVarCo (evidence 8 (G.mkTyVarTy k) ty)
          cast = G.mkGReflRightCo G.Nominal a co
          run = runEncode open . encodeEquality
      assertBool "the kinds differ before using the evidence" (not (G.eqType (G.typeKind a) ty))
      case (shape a, shape (G.mkCastTy a co), run cast) of
        (Just x1, Just x2, Just (eq, facts)) -> do
          x1 @?= x2
          eq @?= F.EEq x1 x2
          let kinds = [rhs | F.EEq lhs rhs <- concatMap expand facts, lhs == typeKind x1]
          forM_ [G.mkTyVarTy k, ty] $ \kind ->
            assertBool "both kinds hold in this scope" (shape kind `elem` map Just kinds)
        _ -> assertFailure "the cast is in scope"
      run (G.mkRepReflCo a) @?= Nothing
  , testCase "coercion arguments retain the proposition and erase the proof" $ do
      let proof i = G.mkCoVarCo (evidence i vx vy)
          encoded co = shape (G.CoercionTy co)
      assertBool "the proposition is in scope" (isJust (encoded (proof 6)))
      encoded (proof 6) @?= (coercionTy <$> shape (G.coercionType (proof 6)))
      encoded (proof 6) @?= encoded (proof 7)
      assertBool "different endpoints" (encoded (G.mkNomReflCo G.intTy) /= encoded (G.mkNomReflCo G.boolTy))
      assertBool "different roles" (encoded (G.mkNomReflCo G.intTy) /= encoded (G.mkRepReflCo G.intTy))
  , testCase "a coercion binder agrees with the arrow GHC uses when the proof is unused" $ do
      let k = tv 6 "k" ty
          a = G.mkTyVarTy (tv 7 "a" (G.mkTyVarTy k))
          ev i = evidence i (G.mkTyVarTy k) ty
          cast i = G.mkCastTy a (G.mkCoVarCo (ev i))
          quantified = G.mkTyCoInvForAllTy (ev 8) (cast 8)
          unused = G.mkTyCoInvForAllTy (ev 8) (cast 9)
          arrow = G.mkInvisFunTy (G.varType (ev 8)) (cast 9)
      assertBool "the binder is in scope" (isJust (shape quantified))
      checkEquality unused arrow
      checkEquality (forall_ x unused) (forall_ x arrow)
      shape quantified @?= shape arrow
  , testCase "a cast under a coercion binder cannot equate Bool with Type outside it" $ do
      let ev = evidence 8 G.boolTy ty
          t = G.mkTyConTy G.promotedTrueDataCon
          body = G.mkCastTy t (G.mkCoVarCo ev)
          outer = G.mkTyCoInvForAllTy ev body
      case (shape t, shape ty, runEncode ctx (encodeArgument Logic.typeSort outer)) of
        (Just v, Just k, Just (_, facts)) ->
          assertBool "the cast needs the bound proof" (F.EEq (typeKind v) k `notElem` concatMap expand facts)
        _ -> assertFailure "the quantified type is closed"
  , testCase "the application Maybe (a |> c) needs c even inside a kind" $ do
      let k = tv 6 "k" ty
          a = tv 7 "a" (G.mkTyVarTy k)
          c = evidence 8 (G.mkTyVarTy k) ty
          body = G.mkTyConApp G.maybeTyCon [G.mkCastTy (G.mkTyVarTy a) (G.mkCoVarCo c)]
          t = forall_ k (forall_ a (G.mkTyCoInvForAllTy c body))
          w = G.mkTyVarTy (tv 9 "w" t)
          erased = appTy (tyCon G.maybeTyCon) . boundVar 0 . boundVar 1 <$> shape ty
      forM_ [t, w] $ \u -> case (erased, runEncode open (encodeArgument Logic.typeSort u)) of
        (Just e, Just (_, facts)) ->
          assertBool "the erased application has no independent projection"
            (view e `notElem` [lhs | F.EEq lhs _ <- concatMap expand facts])
        _ -> assertFailure "the enclosing type is in scope"
  , testCase "a reduction under a forall uses the same bound variable as the body" $ do
      let n = tv 6 "n" G.naturalTy
          arg = G.mkTyVarTy n
          plusZero = G.mkTyConApp G.typeNatAddTyCon [arg, G.mkNumLitTy 0]
          quantified t = G.mkSpecForAllTy n (G.mkTyConApp G.eqTyCon [G.naturalTy, t, arg])
          run = runEncode ctx . encodeArgument Logic.typeSort . quantified
      case (run plusZero, run arg) of
        (Just (before@(F.EApp _ lhs), facts), Just (after@(F.EApp _ rhs), rest)) -> do
          assertBool "the reduction changes the body" (before /= after)
          let equations = concatMap expand facts
              local = boundVar 0 (tyCon G.naturalTyCon)
              call = applyFamily G.typeNatAddTyCon [local, encodeLiteral (G.NumTyLit 0)]
          assertBool "both bodies can be projected"
            (F.EEq (view before) lhs `elem` equations && F.EEq (view after) rhs `elem` concatMap expand rest)
          assertBool "n + 0 reduces to n" (F.EEq call local `elem` equations)
        _ -> assertFailure "both types are closed"
  , testCase "nested lists share each type in their view equations" $ do
      let depth = 16
          input = iterate list G.intTy !! depth
          listHead = tyCon G.listTyCon
          terms = take (depth + 1) (iterate (appTy listHead) (tyCon G.intTyCon))
      case runEncode ctx (encodeArgument Logic.typeSort input) of
        Just (_, facts) -> do
          let equations = concatMap expand facts
              lookups = [t | F.EApp (F.EVar op) t <- Visitor.eapps (F.pAnd facts), op == typeSymbol (F.symbol "typeKind")]
              shared F.EVar{} = True
              shared _ = False
          assertBool "kind lookups refer to the shared terms" (not (null lookups) && all shared lookups)
          forM_ (listHead : terms) $ \t -> case t of
            F.EApp _ v -> length (filter (== F.EEq (view t) v) equations) @?= 1
            _ -> assertFailure "expected a constructed type"
        Nothing -> assertFailure "a closed list type should encode"
  , testCase "the facts for [[y]] in ([[x]], [[y]]) are available without x" $ do
      let nested t = list (list t)
          input = G.mkBoxedTupleTy [nested vx, nested vy]
          run = runEncode ctx{symbolInScope = const True} . encodeArgument Logic.typeSort
      case (run input, run (nested vy)) of
        (Just (_, facts), Just (_, expected)) -> do
          let withoutX p = Logic.binderSymbol x `notElem` F.syms p
          assertBool "the inner list has view equations" (not (null expected))
          let available = concatMap expand (filter withoutX facts)
          forM_ (concatMap expand expected) $ \p ->
            assertBool "the inner list needs only y" (p `elem` available)
        _ -> assertFailure "both variables are in scope"
  , testCase "only Nat and Symbol bind scalar values in refinements" $ do
      Logic.nativeSort G.naturalTy @?= F.FInt
      Logic.nativeSort G.typeSymbolKind @?= F.strSort
      forM_ [G.boolTy, G.charTy, list G.boolTy] $ \k ->
        Logic.nativeSort k @?= Logic.typeSort
  , testCase "a Nat argument uses the binder at the requested sort" $ do
      -- The same n can instantiate a Nat parameter or a polymorphic one.
      let n = tv 6 "n" G.naturalTy
          run sort = runEncode ctx{symbolInScope = const True} (encodeArgument sort (G.mkTyVarTy n))
      run F.FInt @?= Just (F.EVar (Logic.binderSymbol n), [])
      case run Logic.typeSort of
        Just (t, facts) -> do
          t @?= F.EVar (Logic.typeBinderSymbol n)
          let hasKind = F.EEq (typeKind t) (tyCon G.naturalTyCon)
          assertBool "the type has kind Nat" (hasKind `elem` concatMap expand facts)
        Nothing -> assertFailure "the Nat variable is in scope"
  , testCase "promoted constructors keep their application structure" $ do
      let just = G.promotedJustDataCon
          input = G.mkTyConApp just [G.naturalTy, G.mkNumLitTy 3]
          sort = Logic.nativeSort (G.typeKind input)
          headTy = appTy (tyCon just) (tyCon G.naturalTyCon)
      sort @?= Logic.typeSort
      fmap fst (runEncode ctx (encodeArgument sort input))
        @?= Just (appTy headTy (encodeLiteral (G.NumTyLit 3)))
  , testCase "an out-of-scope operand prevents encoding the equality" $
      runEncode ctx (encodeEquality (G.mkNomReflCo vy)) @?= Nothing
  , testCase "exhausting the reduction budget still encodes the rest of the input" $ do
      -- Each of the first 128 occurrences of 3 + 5 spends one visit on
      -- the result 8. The last occurrence must survive as an unreduced call.
      let plus a b = G.mkTyConApp G.typeNatAddTyCon [a, b]
          term = plus (G.mkNumLitTy 3) (G.mkNumLitTy 5)
          input = foldr plus term (replicate 128 term)
          nat = encodeLiteral . G.NumTyLit
          call a b = applyFamily G.typeNatAddTyCon [a, b]
          expected = foldr call (call (nat 3) (nat 5)) (replicate 128 (nat 8))
          result = runEncode ctx (encodeArgument Logic.typeSort input)
      fmap fst result @?= Just expected
  ]
  where
    expand (F.ELet name rhs body) = expand (F.subst1 body (name, rhs))
    expand p = F.splitPAnd p

    evidence i a b = G.mkCoVar (G.mkSystemName (G.mkUnique 'L' i) (G.mkVarOcc "co")) (G.mkNomEqPred a b)
    open = ctx{symbolInScope = const True}
    shape = fmap fst . runEncode open . encodeArgument Logic.typeSort
    checkEquality a b = case (shape a, shape b) of
      (Just l, Just r) -> (l == r) @?= G.eqType a b
      _ -> assertFailure "both types are in scope"
    ctx = EncodingContext
      { familyTable = emptyFamilyLogicMap
      , familyEnvs = (G.emptyFamInstEnv, G.emptyFamInstEnv)
      , symbolInScope = const False
      , shouldSpendFuel = False
      }
    ty = G.liftedTypeKind
    x = tv 1 "a" ty
    y = tv 2 "a" ty
    z = tv 3 "b" ty
    f = tv 4 "f" (G.mkVisFunTyMany ty ty)
    g = tv 5 "f" (G.mkVisFunTyMany ty ty)
    vx = G.mkTyVarTy x
    vy = G.mkTyVarTy y
    vz = G.mkTyVarTy z
    list t = G.mkTyConApp G.listTyCon [t]
    forall_ v = G.mkVisForAllTys [v]
    leaves = [vx, vy, vz, G.boolTy, list vx]
    shapes = leaves ++ [G.mkVisFunTyMany a b | a <- leaves, b <- leaves]
    bodies = shapes ++ [forall_ a t | a <- [x,y,z], t <- shapes]
                    ++ [forall_ a (forall_ b t) | a <- [x,y,z], b <- [x,y,z], t <- shapes]

-- GHC and LH may choose different fresh names. Compare the results of
-- substitution and type application using GHC's nominal equality.
agree :: G.TyVar -> G.Type -> G.Type -> Assertion
agree formal actual body = do
  check "substTyWithInScope" (G.substTyWithInScope scope [formal] [actual] body)
  check "piResultTy" (G.piResultTy (G.mkSpecForAllTy formal body) actual)
  where
    scope = G.mkInScopeSet (G.tyCoVarsOfTypes [actual, body])
    got = toType False $ runIdentity $
      instantiateForallWith (rTVar formal) (ofType actual, typeSort mempty actual)
        (pure (F.EVar F.dummySymbol)) (ofType body)
    check operation expected = assertBool message (G.eqType expected got)
      where
        message = unlines [ "substituting " ++ showPpr formal ++ " ↦ " ++ showPpr actual ++ " in " ++ showPpr body
                          , "GHC." ++ operation ++ " produced " ++ showPpr expected
                          , "LiquidHaskell produced " ++ showPpr got ]
