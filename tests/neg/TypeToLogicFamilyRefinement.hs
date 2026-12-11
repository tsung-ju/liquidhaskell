{-# LANGUAGE DataKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyRefinement where

import Data.Kind (Type)
import Data.Proxy
import GHC.TypeNats (Nat)

type family U :: Nat -> Bool
data B (b :: Bool) = B

{-@ define family Hide b a = {r | false => r == a} @-}
type family Hide (b :: Bool) (a :: Type) :: Type where
  Hide b a = B b

{-@ need :: forall a b c. Proxy a -> Proxy b -> Proxy c
         -> {u:() | (a ~~ b) && (b ~~ c) && false} -> () @-}
need :: forall a b c. Proxy a -> Proxy b -> Proxy c -> () -> ()
need _ _ _ _ = ()

-- GHC distinguishes all three arguments to B. A fallback keyed by the
-- two possible Boolean values would identify two results and prove false.
bad :: ()
bad = need @(Hide (U 0) Int) @(Hide (U 1) Int) @(Hide (U 2) Int) Proxy Proxy Proxy ()
