{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The logical sorts Type and TypeView, their constructors and selectors,
-- and the projections used in refinements.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( typeSort, typeSortSymbol, sortedSyms, tyConNames, typeViewDecl
  , typeSymbol, isTypeSymbol, uniqueSymbol, tyConSymbol, isTyConSymbol, number, uniqueExpr
  , nativeExpr
  , encodeLiteral, tyCon, isTyCon, coercionTy, typeKind
  , applyFamily, familyInverse, cancelLeft, cancelRight
  , isAppTy, isForAllTy, isCoercionTy, isBoundVar, isNumTyLit, isStrTyLit
  , funTyFlags, isFunTy, isAnyFunTy
  , appTy, appTyFun, appTyArg, viewMeasure
  , mkType, view, hasView, boundVar, boundIndex, openness
  , forAllTy, binderType, forAllTyBody
  , numTyLit, charTyLit, strTyLit, observeNum, observeChar, observeStr
  , ExprList, toExprList, emit
  , ExprWriter, restrict, runAndWriter, execAndWriter
  ) where

import Control.Monad ((>=>))
import Control.Monad.Writer.Strict (MonadWriter, Writer, runWriter, tell)
import Data.Bifunctor (second)
import Data.Char (ord)
import qualified Data.HashSet as S
import Data.Monoid (Endo(..))
import qualified Data.Text as T
import qualified GHC.Builtin.Types.Prim as GHC
import qualified GHC.Core.TyCo.Rep as GHC
import qualified GHC.Core.TyCon as GHC
import qualified GHC.Core.Type as GHC
import qualified Liquid.GHC.API as GHC

import Language.Fixpoint.Smt.Theories (dataDeclSymbols)
import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.GHC.Misc () -- Symbolic TyCon

typeTyCon, typeViewTyCon :: F.FTycon
typeTyCon     = F.symbolFTycon (F.dummyLoc (typeSymbol "Type"))
typeViewTyCon = F.symbolFTycon (F.dummyLoc (typeSymbol "TypeView"))

typeSortSymbol :: F.Symbol
typeSortSymbol = F.symbol typeTyCon

typeSort, typeViewSort, tyConNameSort :: F.Sort
typeSort      = F.fTyconSort typeTyCon
typeViewSort  = F.fTyconSort typeViewTyCon
tyConNameSort = F.fTyconSort (F.symbolFTycon (F.dummyLoc (typeSymbol "TyConName")))

typeSymbol :: F.Symbol -> F.Symbol
typeSymbol = F.suffixSymbol "lq##type"

uniqueSymbol :: GHC.Uniquable a => F.Symbol -> a -> F.Symbol
uniqueSymbol name = F.suffixSymbol (typeSymbol name) . F.symbol . show . GHC.getUnique

isTypeSymbol :: F.Symbol -> Bool
isTypeSymbol = F.isPrefixOfSym (typeSymbol "")

-- Two units can both export M.T. Prefix LH's qualified name with the
-- defining unit. Unlike moduleUnitId, unitString also handles Backpack
-- holes and distinguishes different instantiations of the same unit.
tyConSymbol :: F.Symbol -> GHC.TyCon -> F.Symbol
tyConSymbol name tc
  | Just mdl <- GHC.nameModule_maybe (GHC.tyConName tc) =
      F.suffixSymbol (typeSymbol name) (F.mappendSym (prefix mdl) (F.symbol tc))
  | otherwise = uniqueSymbol (F.suffixSymbol name (F.symbol tc)) tc
  where
    prefix mdl = F.symbol (tick ++ GHC.unitString (GHC.moduleUnit mdl) ++ ":")
    tick = if GHC.isDataKindsPromotedDataCon tc then "'" else ""

isTyConSymbol :: F.Symbol -> Bool
isTyConSymbol = F.isPrefixOfSym (F.suffixSymbol (typeSymbol "tycon") "")

tyConName :: GHC.TyCon -> F.Expr
tyConName = F.EVar . tyConSymbol "tycon"

tyConNames :: S.HashSet F.Symbol -> F.SEnv F.Sort
tyConNames used = F.fromListSEnv [(x, tyConNameSort) | x <- S.toList used, isTyConSymbol x]

-- Fixpoint represents the opaque Type sort by integers. Only TypeView
-- has constructors, so an application can have itself as a child.
typeViewDecl :: F.DataDecl
typeViewDecl = F.DDecl typeViewTyCon 0
  -- The @TyCon@ constructor includes algebraic types, primitive
  -- types, promoted data constructors and data families, but excludes
  -- type synonyms and type families. This corresponds to the GHC
  -- predicate @GHC.isGenerativeTyCon tc GHC.Nominal@.
  [ ctor "TyCon" [("tyConName", tyConNameSort)]
  , ctor "NumTyLit"  [("numVal", F.FInt)]
  , ctor "CharTyLit" [("charVal", F.FInt)]
  , ctor "StrTyLit"  [("strVal", F.strSort)]
  , ctor "OpaqueStrTyLit" [("opaqueStrVal", F.FInt)]
  , ctor "CoercionTy" [("coercionType", typeSort)]
  , ctor "BoundVar" [("boundIndex", F.FInt), ("boundKind", typeSort)]
  , ctor "ForAllTy" [("required", F.boolSort), ("binderType", typeSort), ("body", typeSort)]
  , ctor "AppTy" [("appTyFun", typeSort), ("appTyArg", typeSort)]
  ]
  where
    ctor name fields = F.DCtor (loc name) [F.DField (loc x) t | (x, t) <- fields]
    loc = F.dummyLoc . typeSymbol

sortedSyms :: [(F.Symbol, F.Sort)]
sortedSyms = map (second F.tsSort) (dataDeclSymbols typeViewDecl) ++
  [ op "mkType" [typeViewSort, typeSort]
  , op "view"   [typeSort, typeViewSort]
  , op "typeKind" [typeSort, typeSort]

    -- The minimum number of enclosing binders needed to make a term
    -- locally closed, up to nominal equality.
  , op "openness" [typeSort, F.FInt]

  , op "family" [tyConNameSort, typeSort]
  , op "apply"  [typeSort, typeSort, typeSort]

    -- If F is injective in argument i, inverse F i (F xs) = xs[i].
    -- Positions start at zero and include implicit kind arguments.
  , op "inverse"     [tyConNameSort, F.FInt, typeSort, typeSort]

    -- Cancellation also needs the shared operand.
  , op "cancelLeft"  [tyConNameSort, typeSort, typeSort, typeSort]
  , op "cancelRight" [tyConNameSort, typeSort, typeSort, typeSort]
  ]
  where
    op name sorts = (typeSymbol name, F.mkFFunc 0 sorts)

applyTypeSymbol :: F.Symbol -> [F.Expr] -> F.Expr
applyTypeSymbol = F.eApps . F.EVar . typeSymbol

number :: Integer -> F.Expr
number = F.ECon . F.I

uniqueExpr :: GHC.Uniquable a => a -> F.Expr
uniqueExpr = number . toInteger . GHC.getKey . GHC.getUnique

-- Char stores its code point in the CharTyLit constructor. It has no
-- separate integer projection in refinements.
numTyLit, charTyLit, strTyLit :: F.Expr -> F.Expr
numTyLit  x = mkType (applyTypeSymbol "NumTyLit" [x])
charTyLit x = mkType (applyTypeSymbol "CharTyLit" [x])
strTyLit  x = mkType (applyTypeSymbol "StrTyLit" [x])

type ExprList = Endo [F.Expr]

toExprList :: ExprList -> [F.Expr]
toExprList xs = appEndo xs []

emit :: MonadWriter ExprList m => F.Expr -> m ()
emit p = tell (Endo (p :))

type ExprWriter = Writer ExprList

-- Each observation emits a test for its constructor. Following several
-- selectors requires all the tests along the path to hold.
runAndWriter :: ExprWriter a -> (a, F.Expr)
runAndWriter = second (F.pAnd . toExprList) . runWriter

execAndWriter :: ExprWriter a -> F.Expr
execAndWriter = snd . runAndWriter

restrict :: (a -> F.Expr) -> ExprWriter a -> ExprWriter a
restrict condition observation = do
  x <- observation
  emit (condition x)
  pure x

observe :: (F.Expr -> F.Expr) -> (F.Expr -> F.Expr) -> F.Expr -> ExprWriter F.Expr
observe test project e = project e <$ emit (test e)

observeNum, observeChar, observeStr :: F.Expr -> ExprWriter F.Expr
observeNum  = observe isNumTyLit  numVal
observeChar = observe isCharTyLit charVal
observeStr  = observe isStrTyLit  strVal

-- Refinements can mention a stuck Nat or Symbol. Its selector yields an
-- unspecified scalar. Only a guarded literal observation permits reduction.
nativeExpr :: F.Sort -> F.Expr -> F.Expr
nativeExpr sort
  | sort == F.FInt    = fromLiteral "NumTyLit" numVal
  | sort == F.strSort = fromLiteral "StrTyLit" strVal
  | otherwise         = id
  where
    fromLiteral name _ (F.EApp (F.EVar mk) (F.EApp (F.EVar ctor) lit))
      | mk == typeSymbol "mkType", ctor == typeSymbol name = lit
    fromLiteral _ project e = project e

encodeLiteral :: GHC.TyLit -> F.Expr
encodeLiteral (GHC.NumTyLit n) = numTyLit (number n)
encodeLiteral (GHC.CharTyLit c) = charTyLit (number (toInteger (ord c)))
encodeLiteral (GHC.StrTyLit s)
  | all representable chars = strTyLit x
  | otherwise = mkType (applyTypeSymbol "OpaqueStrTyLit" [uniqueExpr s])
  where
    chars = GHC.unpackFS s
    x = F.ESym (F.SL (T.pack chars))
    representable c = c <= '\x2ffff' && (c < '\xd800' || c > '\xdfff')

-- Only view (mkType v) = v holds unconditionally. For a stuck family
-- the solver may choose any view, so check the round trip before using it.
mkType, view, hasView :: F.Expr -> F.Expr
mkType v  = applyTypeSymbol "mkType" [v]
view t    = applyTypeSymbol "view" [t]
hasView t = F.EEq (mkType (view t)) t

field, isView :: F.Symbol -> F.Expr -> F.Expr
field name t = applyTypeSymbol name [view t]
isView name t = F.pAnd [hasView t, F.eApps (F.EVar (F.testSymbol (typeSymbol name))) [view t]]

appTyFun, appTyArg, binderType, forAllTyBody, boundIndex :: F.Expr -> F.Expr
appTyFun     = field "appTyFun"
appTyArg     = field "appTyArg"
binderType   = field "binderType"
forAllTyBody = field "body"
boundIndex   = field "boundIndex"

numVal, charVal, strVal :: F.Expr -> F.Expr
numVal  = field "numVal"
charVal = field "charVal"
strVal  = field "strVal"

tyConView, tyCon :: GHC.TyCon -> F.Expr
tyConView tc = applyTypeSymbol "TyCon" [tyConName tc]
tyCon = mkType . tyConView

isTyCon :: GHC.TyCon -> F.Expr -> F.Expr
isTyCon tc t = F.pAnd [hasView t, F.EEq (view t) (tyConView tc)]

-- Proof irrelevance identifies coercions of the same proposition.
-- The proposition itself is observable through typeKind.
coercionTy :: F.Expr -> F.Expr
coercionTy p = mkType (applyTypeSymbol "CoercionTy" [p])

typeKind :: F.Expr -> F.Expr
typeKind t = applyTypeSymbol "typeKind" [t]

openness :: F.Expr -> F.Expr
openness t = applyTypeSymbol "openness" [t]

boundVar :: Int -> F.Expr -> F.Expr
boundVar i k = mkType (applyTypeSymbol "BoundVar" [number (toInteger i), k])

forAllTy :: GHC.ForAllTyFlag -> F.Expr -> F.Expr -> F.Expr
forAllTy flag k body = mkType (applyTypeSymbol "ForAllTy" [required, k, body])
  where required = if GHC.isVisibleForAllTyFlag flag then F.PTrue else F.PFalse

isAppTy, isForAllTy, isCoercionTy, isBoundVar :: F.Expr -> F.Expr
isAppTy      = isView "AppTy"
isForAllTy   = isView "ForAllTy"
isCoercionTy = isView "CoercionTy"
isBoundVar   = isView "BoundVar"

isNumTyLit, isCharTyLit, isStrTyLit :: F.Expr -> F.Expr
isNumTyLit  = isView "NumTyLit"
isCharTyLit = isView "CharTyLit"
isStrTyLit  = isView "StrTyLit"

funTyFlags :: [GHC.FunTyFlag]
funTyFlags = [GHC.FTF_T_T, GHC.FTF_T_C, GHC.FTF_C_T, GHC.FTF_C_C]

-- GHC represents an arrow as FunTy only when its TyCon is saturated.
-- The arity counts the runtime representations and, for FUN, the multiplicity.
isFunTy :: GHC.FunTyFlag -> F.Expr -> F.Expr
isFunTy flag t = execAndWriter $ do
  let tc = GHC.funTyFlagTyCon flag
      arity = GHC.tyConArity tc
  appHead <- applyNM arity (observe isAppTy appTyFun) t
  emit $ isTyCon tc appHead

applyNM :: Monad m => Int -> (a -> m a) -> (a -> m a)
applyNM n f
  | n <= 0    = pure
  | otherwise = applyNM (n - 1) f >=> f

isAnyFunTy :: F.Expr -> F.Expr
isAnyFunTy t = F.pOr [isFunTy flag t | flag <- funTyFlags]

appTy :: F.Expr -> F.Expr -> F.Expr
appTy f a = mkType (applyTypeSymbol "AppTy" [f, a])

-- PLE can construct new types after substituting into a family equation.
viewMeasure :: F.Rewrite
viewMeasure = F.SMeasure (typeSymbol "view") (typeSymbol "mkType") ["v"] (F.EVar "v")

applyFamily :: GHC.TyCon -> [F.Expr] -> F.Expr
applyFamily tc = foldl' apply (applyTypeSymbol "family" [tyConName tc])
  where
    apply f a = applyTypeSymbol "apply" [f, a]

familyInverse :: GHC.TyCon -> Integer -> F.Expr -> F.Expr
familyInverse tc i result = applyTypeSymbol "inverse" [tyConName tc, number i, result]

cancelLeft, cancelRight :: GHC.TyCon -> F.Expr -> F.Expr -> F.Expr
cancelLeft  tc fixed result = applyTypeSymbol "cancelLeft"  [tyConName tc, fixed, result]
cancelRight tc fixed result = applyTypeSymbol "cancelRight" [tyConName tc, fixed, result]
