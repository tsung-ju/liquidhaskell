{-# LANGUAGE DataKinds, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicStuckBool where

import GHC.TypeNats (Nat)

type family U :: Nat -> Bool
data B (b :: Bool) = B

{-@ onePair :: forall a b c. B a -> B b -> B c
            -> {u:() | a ~~ b || a ~~ c || b ~~ c} -> () @-}
onePair :: B a -> B b -> B c -> () -> ()
onePair _ _ _ _ = ()

-- A stuck type of kind Bool need not be either promoted constructor.
bad :: ()
bad = onePair (B @'True) (B @'False) (B @(U 0)) ()
