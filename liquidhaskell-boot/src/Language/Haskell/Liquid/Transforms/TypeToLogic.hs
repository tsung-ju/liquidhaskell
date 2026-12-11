{-# LANGUAGE OverloadedStrings #-}

-- | Translate GHC kinds and quantified binders to the sorts used in refinements.
module Language.Haskell.Liquid.Transforms.TypeToLogic
  ( nativeSort, typeSort
  , binderSymbol, typeBinderSymbol, binderKind, binderReft, specBinding, specBindings
  , nonnegative
  ) where

import Data.Bifunctor (second)
import Data.Maybe (maybeToList)
import qualified GHC.Core.Type as GHC
import qualified Liquid.GHC.API as GHC

import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( typeSort, uniqueSymbol, number )
import Language.Haskell.Liquid.Types.RefType (toType)
import Language.Haskell.Liquid.Types.RType (RTVar(..), RTyVar(..), RTVInfo(..), SpecRTVar, rTVarLogicName)
import Language.Haskell.Liquid.UX.Config (Config, typeToLogic)

binderSymbol :: GHC.Var -> F.Symbol
binderSymbol = uniqueSymbol "var"

typeBinderSymbol :: GHC.Var -> F.Symbol
typeBinderSymbol = uniqueSymbol "tyvar"

-- Only Nat and Symbol bind scalar values in refinements. Promoted data
-- use the same type constructors and applications as other types.
nativeSort :: GHC.Kind -> F.Sort
nativeSort k
  | GHC.eqType k GHC.naturalTy      = F.FInt
  | GHC.eqType k GHC.typeSymbolKind = F.strSort
  | otherwise                       = typeSort

nonnegative :: F.Expr -> F.Expr
nonnegative = F.PAtom F.Le (number 0)

binderReft :: Config -> F.Sort -> F.SortedReft
binderReft cfg F.FInt | typeToLogic cfg = F.RR F.FInt (F.Reft (F.vv_, nonnegative (F.EVar F.vv_)))
binderReft _ sort = F.trueSortedReft sort

binderKind :: SpecRTVar -> GHC.Kind
binderKind (RTVar (RTV v) info) = case info of
  -- A resolved binder can have a synthetic TyVar. Use its stored kind,
  -- accounting for LH's representation of Nat and Symbol as Int and String.
  RTVInfo{rtv_kind = k, rtv_is_val = isVal}
    | isVal, GHC.eqType ty GHC.intTy    -> GHC.naturalTy
    | isVal, GHC.eqType ty GHC.stringTy -> GHC.typeSymbolKind
    | otherwise -> ty
    where ty = toType False k
  RTVNoInfo{} -> GHC.tyVarKind v

specBindings :: Config -> SpecRTVar -> [(F.Symbol, F.SortedReft)]
specBindings cfg = maybeToList . fmap (second (binderReft cfg)) . specBinding cfg

specBinding :: Config -> SpecRTVar -> Maybe (F.Symbol, F.Sort)
specBinding cfg a = do
  x <- rTVarLogicName cfg a
  pure (x, nativeSort (binderKind a))
