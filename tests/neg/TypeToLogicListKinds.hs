{-# LANGUAGE DataKinds, KindSignatures, ScopedTypeVariables, TypeApplications #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicListKinds where

import Data.Kind (Type)
import Data.Proxy
import GHC.TypeLits (Symbol)

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- The empty lists have different element kinds.
bad :: ()
bad = same @(Proxy ('[] :: [Bool])) @(Proxy ('[] :: [Symbol])) Proxy Proxy ()
