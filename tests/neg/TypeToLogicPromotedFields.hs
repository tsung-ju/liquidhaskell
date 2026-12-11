{-# LANGUAGE DataKinds, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
module TypeToLogicPromotedFields where

import Data.Proxy
import Data.Kind (Type)
import GHC.TypeLits (Nat)

type family F :: Bool -> Nat

{-@ different :: forall a b. Proxy a -> Proxy b -> {u:() | a /= b} -> () @-}
different :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
different _ _ _ = ()

-- Instantiating k with Nat and x with F 'True makes the two types
-- identical. Encoding the polymorphic and concrete fields must agree.
bad :: forall k (x :: k). Proxy x -> ()
bad _ = different @(Proxy ('Just x)) @(Proxy ('Just (F 'True))) Proxy Proxy ()

witness :: ()
witness = bad @Nat @(F 'True) Proxy
