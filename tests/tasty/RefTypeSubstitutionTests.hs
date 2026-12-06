{-# LANGUAGE OverloadedStrings #-}

module RefTypeSubstitutionTests (refTypeSubstitutionTests) where

import qualified GHC.Builtin.Types as G
import qualified GHC.Core.Type as G
import qualified GHC.Core.TyCo.Compare as G
import qualified GHC.Types.Var as G
import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.Bare.Plugged (makePluggedDataCon)
import Language.Haskell.Liquid.Types.PredType (DataConP(..), dataConPSpecType, makeTyConInfo)
import Language.Haskell.Liquid.Types.RefType
  ( freeTyVars, ofType, subts, symbolRTyVar, uReft )
import Language.Haskell.Liquid.Types.RType
import Language.Haskell.Liquid.Types.Types (SubsTy(subt))
import Language.Haskell.Liquid.Types.RTypeOp (toRTypeRep, ty_preds)
import qualified Liquid.GHC.API as G (dataConSig, dataConWorkId)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit

binder :: F.Symbol -> F.Symbol -> SpecRTVar
binder tv x = RTVar (symbolRTyVar tv) (RTVInfo x (RVar (symbolRTyVar "k") NoReft) True True)

refined :: F.Symbol -> F.Symbol -> F.Symbol -> SpecType
refined tv x y = RVar (symbolRTyVar tv) (uReft ("v", F.EEq (F.EVar x) (F.EVar y)))

nameInSort :: F.Symbol -> RSort
nameInSort = RExprArg . F.dummyLoc . F.EVar

refTypeSubstitutionTests :: TestTree
refTypeSubstitutionTests = testGroup "Refinement type substitution"
  [ testCase "forall scopes over its body, outside its own kind and refinement" $ do
      let a = RTVar (symbolRTyVar "a") (RTVInfo "x" (nameInSort "x") True True)
          body = refined "a" "x" "y"
          t = RAllT a body (uReft ("v", F.EVar "x"))
      F.syms t @?= F.syms [F.EVar "x", F.EVar "y" :: F.Expr]
      -- Substitute y with x. Only the bound x in the body must be renamed.
      case F.subst1 t ("y", F.EVar "x") of
        RAllT (RTVar _ RTVInfo{rtv_name = z, rtv_kind = RExprArg k}) t' r -> do
          assertBool "fresh forall" (z /= "x")
          F.val k @?= F.EVar "x"
          F.syms r @?= F.syms (F.EVar "x" :: F.Expr)
          F.syms t' @?= F.syms [F.EVar z, F.EVar "x" :: F.Expr]
        _ -> assertFailure "expected a forall with its kind"

  , testCase "sort compatibility compares the scope of occurrences on both sides" $ do
      let allTy x t = RAllT (binder x x) t NoReft
          var x = RVar (symbolRTyVar x) NoReft :: RSort
          shadowed = allTy "a" (allTy "a" (var "a"))
          inner = allTy "b" (allTy "a" (var "a"))
          outer = allTy "b" (allTy "a" (var "b"))
      shadowed @?= inner
      inner @?= shadowed
      assertBool "inner versus outer" (shadowed /= outer && outer /= shadowed)
      assertBool "bound versus free" (allTy "a" (var "a") /= allTy "b" (var "a"))

  , testCase "a character type literal has the same refinement type as Char" $
      (ofType (G.mkCharLitTy 'q') :: RSort) @?= ofType G.charTy

  , testCase "a function parameter binds occurrences in the arrow refinement" $ do
      let t = RFun "x" defRFInfo (argument "input") (argument "x")
                (uReft ("v", F.EEq (F.EVar "x") (F.EVar "outer")))
          argument x = RExprArg (F.dummyLoc (F.EVar x)) :: SpecType
      F.syms t @?= F.syms [F.EVar "input", F.EVar "outer" :: F.Expr]

  , testCase "type substitution reaches a variable inside a compound kind" $ do
      let k@(RTV kv) = symbolRTyVar "k"
          RTV fv = symbolRTyVar "f"
          arrow t = G.mkVisFunTyMany t G.liftedTypeKind
          f = RTV (G.setVarType fv (arrow (G.mkTyVarTy kv)))
          RTV result = subt (k, ofType G.boolTy :: RSort) f
      assertBool "domain substituted" (G.eqType (G.tyVarKind result) (arrow G.boolTy))

  , testCase "constructor constraints and worker predicates use their enclosing type binders" $ do
      -- GHC's equality dictionary has a primitive equality constraint and no value fields.
      let dc = G.eqDataCon
          (vs, theta, _, result) = G.dataConSig dc
          names = map symbolRTyVar ["kind", "left", "right"]
          rename = zip (map RTV vs) names
          pos = F.dummyPos "constructor"
          predicate = PV "p" (RVar (symbolRTyVar "right") NoReft) []
          spec = DataConP pos dc names [predicate] (map ofType theta) []
                   (subts rename (ofType result :: SpecType)) False "Test" pos
          plugged = F.val (makePluggedDataCon False mempty (makeTyConInfo mempty [] []) (F.dummyLoc spec))
      map (map ty_var_value . freeTyVars) (dcpTyConstrs plugged) @?= [names]
      let worker = lookup (G.dataConWorkId dc) (dataConPSpecType False plugged)
      case ty_preds . toRTypeRep <$> worker of
        Just [p] ->
          map ty_var_value (freeTyVars (ptype p)) @?= map RTV (drop 2 vs)
        _ -> assertFailure "expected a worker with the wrapper's predicate"

  , testCase "a predicate argument scopes over later argument types and the body" $ do
      let prop :: RTProp RTyCon RTyVar RReft
          prop = RProp [("x", nameInSort "outer"), ("y", nameInSort "x")] (refined "a" "y" "free")
      case F.subst1 prop ("free", F.EVar "x") of
        RProp [(x, RExprArg first), (y, RExprArg second)] body -> do
          assertBool "fresh first parameter" (x /= "x")
          F.val first @?= F.EVar "outer"
          F.val second @?= F.EVar x
          F.syms body @?= F.syms [F.EVar y, F.EVar "x" :: F.Expr]
        _ -> assertFailure "expected two predicate arguments"

  , testCase "freshening a predicate formal also renames its argument expression" $ do
      let p = PV "p" (nameInSort "y")
                [(nameInSort "outer", "x", F.EVar "x"), (nameInSort "x", "y", F.EVar "other")]
          t = RAllP p (refined "a" "free" "outside")
      case F.subst1 t ("free", F.EVar "x") of
        RAllP (PV _ (RExprArg ret) [(_, x, ex), (RExprArg arg, y, ey)]) _ -> do
          assertBool "fresh predicate parameter" (x /= "x")
          ex @?= F.EVar x
          F.val arg @?= F.EVar x
          ey @?= F.EVar "other"
          F.val ret @?= F.EVar y
        _ -> assertFailure "expected a predicate with two parameters"
  ]
