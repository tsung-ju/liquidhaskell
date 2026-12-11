module Language.Haskell.Liquid.Bare.Plugged.Foralls
  ( PlugForalls, ForallPosition(..), matchForalls, plugNestedForalls, usesNonValueBinder ) where

import qualified Data.HashSet as S
import qualified Data.List as L
import Data.Maybe (fromMaybe)

import qualified Language.Fixpoint.Types as F
import qualified Liquid.GHC.API as Ghc
import Language.Haskell.Liquid.Types.RefType (updateRTVar)
import Language.Haskell.Liquid.Types.RType
import Language.Haskell.Liquid.Types.RTypeOp (foldRType, mkUnivs)

-- The two modes agree on the logical binders for Nat and Symbol.
-- Other binders change the meaning of a signature only if a refinement
-- in their scope mentions them.
usesNonValueBinder :: SpecType -> Bool
usesNonValueBinder t = foldRType used (used False t) t
  where
    used :: Bool -> SpecType -> Bool
    used False (RAllT (RTVar _ RTVInfo{rtv_name = x, rtv_is_val = False}) body _) =
      x `S.member` F.syms body
    used found _ = found

data ForallPosition = TopLevel | Nested

type PlugForalls a = ForallPosition -> [(SpecRTVar, RReft)] -> [(SpecRTVar, RReft)] -> SpecType -> a

plugNestedForalls :: PlugForalls a -> (SpecType -> SpecType -> SpecType) -> SpecType -> SpecType -> a
plugNestedForalls plug go ht lt = plug Nested hs src (go hbody lbody)
  where
    (hs, hbody) = foralls ht
    (src, lbody) = foralls lt
    foralls (RAllT a t r) = let (as, body) = foralls t in ((a, r):as, body)
    foralls t = ([], t)

-- GHC determines the order of type applications. The specification supplies
-- the names used in refinements. An unused GHC binder may have the same
-- name as a different parameter in the specification.
matchForalls :: [(RTyVar, RTyVar)] -> (SpecRTVar -> SpecRTVar) -> PlugForalls (Either ([F.Symbol], F.Symbol) SpecType)
matchForalls matches implicitBinder position hs src body
  | x:_ <- unbound = Left (map (name . fst) hs, x)
  | otherwise = Right result
  where
    result = mkUnivs binders [] body
    var = ty_var_value . fst
    occ (RTV v) = F.symbol (Ghc.varName v)
    name a = fromMaybe (occ (ty_var_value a)) (rTVarName a)
    source w = L.find ((== w) . var) src

    -- First match variables by their occurrences in the two types. Pair
    -- unused binders in order when the counts agree. If the spec omits
    -- any, only a shared name identifies the intended binder.
    matched = [(v, w) | (v, w) <- matches, v `elem` map var hs]
    missingHs = [v | v <- map var hs, v `notElem` map fst matched]
    missingSrc = [v | v <- map var src, v `notElem` map snd matched]
    missing
      | length missingHs == length missingSrc = zip missingHs missingSrc
      | otherwise = [(v, w) | v <- missingHs, w <- missingSrc, occ v == occ w]
    assignment = matched ++ missing
    specName w = maybe (occ w) (name . fst) (source w)
    -- Dropping a used source binder would expose its occurrences to the
    -- enclosing scope. This matters even if the outer name has the same sort.
    unbound = [name a | (a, r) <- src, ty_var_value a `notElem` map snd assignment
                      , not (isTauto r) || name a `S.member` F.syms result]

    reserved = F.syms (mkUnivs src [] body)
                 `S.union` S.fromList (map (name . fst) src ++ map (specName . snd) assignment)
    binders = snd (L.mapAccumL bind reserved hs)
    bind scope (h, r) =
      let owner = lookup (ty_var_value h) assignment
          spec = owner >>= source
          (scope', x) = maybe (F.freshInNS (name h) scope) (\w -> (scope, specName w)) owner
          binder = resultBinder (updateRTVar h) (fst <$> spec)
      in (scope', (setRTVarName x binder, maybe r snd spec))

    -- An explicit nested forall already uses the spec binder in its body.
    resultBinder h (Just a) | Nested <- position = case ty_var_info a of
      RTVNoInfo pol -> setRtvPol (h { ty_var_value = ty_var_value a }) pol
      RTVInfo{}     -> a
    resultBinder h _ = implicitBinder h
