{-# LANGUAGE OverloadedStrings #-}

module RefTypeSubstitutionTests (refTypeSubstitutionTests) where

import Control.Monad (forM_)
import Data.Functor.Identity (runIdentity)
import GHC.Exts (fromList)
import qualified GHC.Builtin.Types as G
import qualified GHC.Core.Type as G
import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.Types.RefType
  ( freeTyVars, instantiateForallWith, ofType, rTypeSort, strengthen, strengthenRefTypeGen, symbolRTyVar, typeSort, uReft )
import Language.Haskell.Liquid.Types.RType
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit

binder :: F.Symbol -> F.Symbol -> SpecRTVar
binder tv x = RTVar (symbolRTyVar tv) (RTVInfo x (RVar (symbolRTyVar "k") NoReft) False True)

typeVar :: SpecRTVar -> SpecType
typeVar v = RVar (ty_var_value v) mempty

sortOf :: SpecRTVar -> F.Sort
sortOf v = F.FObj (F.symbol (ty_var_value v))

refined :: F.Symbol -> F.Symbol -> F.Symbol -> SpecType
refined tv x y = RVar (symbolRTyVar tv) (uReft ("v", F.EEq (F.EVar x) (F.EVar y)))

nameInSort :: F.Symbol -> RSort
nameInSort = RExprArg . F.dummyLoc . F.EVar

openForall :: Monad m => SpecRTVar -> SpecType -> m F.Expr -> SpecType -> m SpecType
openForall formal arg = instantiateForallWith formal (arg, rTypeSort mempty arg)

refTypeSubstitutionTests :: TestTree
refTypeSubstitutionTests = testGroup "Refinement type substitution"
  [ testCase "a forall binds its name only in its body" $ do
      let a = RTVar (symbolRTyVar "a") (RTVInfo "x" (nameInSort "x") False True)
          body = refined "a" "x" "y"
          t = RAllT a body (uReft ("v", F.EVar "x"))
      F.syms t @?= F.syms [F.EVar "x", F.EVar "y" :: F.Expr]
      -- Substituting y ↦ x must rename only the x bound in the body.
      case F.subst1 t ("y", F.EVar "x") of
        RAllT (RTVar _ RTVInfo{rtv_name = z, rtv_kind = RExprArg k}) t' r -> do
          assertBool "fresh forall" (z /= "x")
          F.val k @?= F.EVar "x"
          F.syms r @?= F.syms (F.EVar "x" :: F.Expr)
          F.syms t' @?= F.syms [F.EVar z, F.EVar "x" :: F.Expr]
        _ -> assertFailure "expected a forall with its kind"

  , testCase "a type argument's free names survive opening the formal and an inner forall" $ do
      let a = binder "a" "x"
          arg = refined "b" "x" "inner"
          body = RAllT (binder "c" "inner") (refined "a" "x" "inner") mempty
          result = runIdentity (openForall a arg (pure (F.EVar "actual")) body)
      case result of
        RAllT inner (RVar tv r) _ -> do
          tv @?= symbolRTyVar "b"
          assertBool "fresh inner binder" (rTVarName inner /= Just "inner")
          F.syms result @?= F.syms (map F.EVar ["x", "inner", "actual"] :: [F.Expr])
          assertBool "inner occurrence stays bound" (maybe False (`elem` F.syms r) (rTVarName inner))
        _ -> assertFailure "expected a refined type under a forall"

  , testCase "a used logical binder requires an argument even when its type is phantom" $ do
      let formal = binder "a" "x"
          arg = RVar (symbolRTyVar "t") mempty
          body = refined "b" "x" "y"
      case openForall formal arg Nothing body of
        Nothing -> pure ()
        Just _  -> assertFailure "the used binder was dropped"

  , testCase "a nested type binder cannot capture a free type variable of the argument" $ do
      let a = binder "a" "first"
          b = binder "b" "second"
          body = RAllT b (RFun "arg" defRFInfo (typeVar a) (typeVar b) mempty) mempty
          result = openForall a (typeVar b) Nothing body
      case result of
        Just opened@(RAllT b' (RFun _ _ (RVar input _) (RVar output _) _) _) -> do
          input @?= ty_var_value b
          output @?= ty_var_value b'
          assertBool "distinct type identities" (input /= output)
          map ty_var_value (freeTyVars opened) @?= [input]
        _ -> assertFailure "expected a forall over an arrow"

  , testCase "substitution reaches a type variable used only in a refinement sort" $ do
      let a = binder "a" "first"
          b = binder "b" "second"
          annotated = RVar (symbolRTyVar "c") (uReft ("v", F.ECst (F.EVar "v") (sortOf a)))
          body = RAllT b annotated mempty
      case openForall a (typeVar b) Nothing body of
        Just (RAllT inner (RVar _ (MkUReft (F.Reft (_, F.ECst _ sort)) _)) _) -> do
          assertBool "fresh inner type variable" (ty_var_value inner /= ty_var_value b)
          sort @?= sortOf b
        _ -> assertFailure "expected the substituted sort under a forall"

  , testCase "a free variable in the argument's compound SMT sort escapes capture" $ do
      let a = binder "a" "x"
          b = binder "b" "y"
          annotation t = F.FFunc (F.FApp (F.FObj "List") t) t
          var = ty_var_value
          arg = RVar (symbolRTyVar "c") (uReft ("v", F.ECst (F.EVar "v") (annotation (sortOf b))))
          body = RAllT b (RFun "u" defRFInfo (RVar (var a) mempty)
                    (RVar (var b) (uReft ("w", F.ECst (F.EVar "w") (annotation (sortOf b))))) mempty) mempty
      case openForall a arg Nothing body of
        Just (RAllT inner (RFun _ _ (RVar _ input) (RVar _ output) _) _) -> do
          assertBool "fresh type variable" (var inner /= var b)
          let castSort (MkUReft (F.Reft (_, F.ECst _ t)) _) = Just t
              castSort _ = Nothing
          castSort input @?= Just (annotation (sortOf b))
          castSort output @?= Just (annotation (sortOf inner))
        _ -> assertFailure "expected two sort annotations under a forall"

  , testCase "strengthening aligns logical binders and preserves the other side's free name" $ do
      let left = RAllT (binder "a" "x") (refined "a" "x" "outside") mempty
          right = RAllT (binder "b" "y") (refined "b" "y" "x") mempty
          expected = F.syms [F.EVar "x", F.EVar "outside" :: F.Expr]
      F.syms (strengthenRefTypeGen left right) @?= expected
      F.syms (strengthenRefTypeGen left (refined "a" "outside" "x")) @?= expected
      F.syms (strengthenRefTypeGen (refined "a" "outside" "x") left) @?= expected

  , testCase "a free structural sort survives paired and one-sided strengthening" $ do
      let a = binder "a" "x"
          b = binder "b" "y"
          z = binder "z" "actual"
          outer = sortOf a
          annotation = F.ECst (F.EVar "v") outer
          q = symbolRTyVar "q"
          bare = RVar q mempty
          annotated = RVar q (uReft ("v", annotation))
          lhs = RAllT a bare mempty
          check t = case t of
            RAllT inner body _ -> do
              assertBool "fresh structural binder" (ty_var_value inner /= ty_var_value a)
              case openForall inner (typeVar z) Nothing body of
                Just (RVar _ (MkUReft (F.Reft (_, e)) _)) -> e @?= annotation
                _ -> assertFailure "expected the original free sort after opening"
            _ -> assertFailure "expected a strengthened forall"
      forM_ [strengthenRefTypeGen lhs (RAllT b annotated mempty),
             strengthenRefTypeGen lhs annotated, strengthenRefTypeGen annotated lhs] check

  , testCase "alpha-renaming reaches constant sorts and both KVar substitution ranges" $ do
      let a = binder "a" "x"
          b = binder "b" "y"
          expression :: [(F.Symbol, F.Sort)] -> F.Sort -> F.Expr
          expression extra t = F.PKVar "p" (fromList ((F.symbol (ty_var_value b), F.FFunc t t) : extra))
            (F.catKVarSubst mempty [("arg", F.ECon (F.L "lit" t))])
          annotated = RVar (symbolRTyVar "q") (uReft ("v", expression [] (sortOf b)))
          body = RAllT b (RFun "u" defRFInfo (typeVar a) annotated mempty) mempty
      case openForall a (typeVar b) Nothing body of
        Just (RAllT inner (RFun _ _ (RVar input _) (RVar _ (MkUReft (F.Reft (_, e)) _)) _) _) -> do
          input @?= ty_var_value b
          assertBool "fresh inner binder" (ty_var_value inner /= input)
          e @?= expression [(F.symbol (ty_var_value a), sortOf b)] (sortOf inner)
        _ -> assertFailure "expected a renamed KVar under a forall"

  , testCase "type application composes KVar ranges once and preserves the incoming argument" $ do
      let a = binder "a" "x"
          v = ty_var_value a
          name = F.symbol v
          sort = F.FObj name
          RTV ghcVar = v
          list = ofType (G.mkTyConApp G.listTyCon [G.mkTyVarTy ghcVar])
          image = rTypeSort mempty arg
          literal t = F.ECon (F.L "w" t)
          kvar t = F.PKVar "p" (fromList [(name, F.FFunc t t)]) (F.mkKVarSubst [("w", literal t)])
          body = RFun "u" defRFInfo (RVar v mempty) (RExprArg (F.dummyLoc (kvar sort))) mempty
          arg = list `strengthen` uReft ("v", literal sort)
      case instantiateForallWith a (arg, image) Nothing body of
        Just (RFun _ _ (RApp _ [RVar element _] _ (MkUReft (F.Reft (_, e)) _)) (RExprArg result) _) -> do
          element @?= v
          e @?= literal sort
          F.val result @?= kvar image
        _ -> assertFailure "expected the unchanged incoming argument and instantiated KVar"

  , testCase "type application uses the module's embedding for a concrete Core argument" $ do
      let a = binder "a" "x"
          formalSort = sortOf a
          embeds = F.tceInsert G.boolTyCon F.FInt F.NoArgs mempty
          arg = ofType G.boolTy
          cast t = F.ECst (F.EVar "v") t
          body = RExprArg (F.dummyLoc (cast formalSort))
      case instantiateForallWith a (arg, rTypeSort embeds arg) Nothing body of
        Just (RExprArg e) -> F.val e @?= cast F.FInt
        _ -> assertFailure "expected the embedded Core argument sort"

  , testCase "an embedded free sort index survives instantiation under FAbs" $ do
      let a = binder "a" "x"
          arg = ofType G.boolTy
          embeds = F.tceInsert G.boolTyCon (F.FVar 0) F.NoArgs mempty
          annotation = F.FAbs 0 (F.FFunc (F.FVar 0) (sortOf a))
          body = RExprArg (F.dummyLoc (F.ECst (F.EVar "v") annotation))
      case instantiateForallWith a (arg, rTypeSort embeds arg) Nothing body of
        Just (RExprArg (F.Loc _ _ (F.ECst _ (F.FAbs i t)))) -> do
          assertBool "fresh numeric binder" (i /= 0)
          t @?= F.FFunc (F.FVar i) (F.FVar 0)
        _ -> assertFailure "expected a quantified sort annotation"

  , testCase "translating a GHC forall preserves free indices from embeddings" $ do
      let RTV v = symbolRTyVar "a"
          embeds = F.tceInsert G.boolTyCon (F.FVar 0) F.NoArgs mempty
          ty = G.mkVisForAllTys [v] (G.mkVisFunTyMany (G.mkTyVarTy v) G.boolTy)
      case typeSort embeds ty of
        F.FAbs i body -> do
          assertBool "fresh forall" (i /= 0)
          body @?= F.FFunc (F.FVar i) (F.FVar 0)
        t -> assertFailure (show t)

  , testCase "a logical formal under ETAbs and ETApp demands its argument" $ do
      let a = binder "a" "x"
          expr = F.ETAbs (F.ETApp (F.EVar "x") F.FInt) "x"
          body = RExprArg (F.dummyLoc expr)
          open actual = openForall a (ofType G.intTy) actual body
      case open Nothing of
        Nothing -> pure ()
        Just _ -> assertFailure "the used logical argument was skipped"
      case open (Just (F.EVar "y")) of
        Just (RExprArg e) -> F.val e @?= F.ETAbs (F.ETApp (F.EVar "y") F.FInt) "x"
        _ -> assertFailure "expected the logical argument under the type abstraction"

  , testCase "sort substitution reaches expression arguments, predicate actuals and holes" $ do
      let a = binder "a" "x"
          b = binder "b" "y"
          tv = ty_var_value
          annotation v = F.ECst (F.EVar "value") (F.FObj (F.symbol (tv v)))
          used = PV "p" NoReft [(NoReft, "arg", annotation a)]
          refin = MkUReft mempty (Pr [used])
          predVar = PV "p" (RVar (tv a) NoReft) [(RVar (tv a) NoReft, "arg", F.EVar "arg")]
          body = RAllP predVar (RAppTy (RHole refin) (RExprArg (F.dummyLoc (annotation a))) mempty)
      case openForall a (typeVar b) Nothing body of
        Just (RAllP p (RAppTy (RHole (MkUReft _ (Pr [u]))) (RExprArg e) _)) -> do
          F.val e @?= annotation b
          ptype p @?= RVar (tv b) NoReft
          pargs p @?= [(RVar (tv b) NoReft, "arg", F.EVar "arg")]
          pargs u @?= [(NoReft, "arg", annotation b)]
        _ -> assertFailure "expected a refined expression argument"

  , testCase "logic type abstractions shadow and avoid capture in sort annotations" $ do
      let a = binder "a" "x"
          b = binder "b" "y"
          name = F.symbol . ty_var_value
          cast n = F.ECst (F.EVar "v") (F.FObj n)
          open e = openForall a (typeVar b) Nothing
                     (RExprArg (F.dummyLoc e))
      case open (F.ETAbs (cast (name a)) (name a)) of
        Just (RExprArg e) -> F.val e @?= F.ETAbs (cast (name a)) (name a)
        _ -> assertFailure "expected a shadowing type abstraction"
      case open (F.ETAbs (F.EEq (cast (name a)) (cast (name b))) (name b)) of
        Just (RExprArg (F.Loc _ _ (F.ETAbs body z))) -> do
          assertBool "fresh logic type binder" (z /= name b)
          body @?= F.EEq (cast (name b)) (cast z)
        _ -> assertFailure "expected a fresh type abstraction"

  , testCase "a character type literal has the same refinement type as Char" $
      (ofType (G.mkCharLitTy 'q') :: RSort) @?= ofType G.charTy
  ]
