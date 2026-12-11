{-# LANGUAGE AllowAmbiguousTypes, KindSignatures, ScopedTypeVariables, TypeApplications #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicPhantomBinder where

import Data.Kind (Type)

data P a = P

{-@ same :: forall b c. P b -> P c -> {u:() | b ~~ c} -> () @-}
same :: forall a (b :: Type) c. P a -> P c -> () -> ()
same _ _ _ = ()

-- Comparing the middle and last arguments here would prove Int ~~ Bool.
bad :: ()
bad = same @Int @Bool @Bool P P ()
