{-# LANGUAGE DataKinds, GADTs, PolyKinds, TypeFamilies, TypeApplications, ScopedTypeVariables #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicFamilyKindMismatch where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))

data Equal a b where Refl :: Equal a a

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ reflect family Test @-}
type family Test (t :: Type) :: Type where
  Test (f (x :: Type)) = Bool
  Test y = String

{-@ reflect family Partial @-}
type family Partial (t :: Type -> Type) :: Type where
  Partial (f (x :: Type)) = Bool
  Partial y = Int

wrongKind :: forall t. Equal t (Proxy 'True) -> ()
wrongKind Refl = same @(Test t) @Bool Proxy Proxy ()

invisible :: forall t. Equal t (Proxy :: Type -> Type) -> ()
invisible Refl = same @(Partial t) @Bool Proxy Proxy ()

unknown :: forall (t :: Type). Proxy t -> ()
unknown _ = same @(Test t) @String Proxy Proxy ()
