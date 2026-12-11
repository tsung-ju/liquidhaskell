{-# LANGUAGE AllowAmbiguousTypes, DataKinds, GADTs, ScopedTypeVariables, TypeFamilyDependencies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicNonInjectiveFamily where

import Data.Kind (Type)
import GHC.TypeNats (Nat)

data Equal a b where
  Refl :: Equal a a

type family Choose (n :: Nat) :: Type -> Type
type instance Choose 0 = Maybe
type instance Choose 1 = Maybe

-- Refl is possible with n = 0 and m = 1.
{-@ familyInputs :: forall n m. Equal (Choose n Bool) (Choose m Bool)
                 -> {v:Bool | n ~~ m} @-}
familyInputs :: forall n m. Equal (Choose n Bool) (Choose m Bool) -> Bool
familyInputs Refl = True

type family Key a b c = r | r -> a c
type instance Key a Bool c = (a, c)
type instance Key a Int  c = (a, c)

-- The same result permits both Bool and Int in the middle position.
{-@ middle :: forall b y. Equal (Key () b ()) (Key () y ()) -> {v:Bool | b ~~ y} @-}
middle :: forall b y. Equal (Key () b ()) (Key () y ()) -> Bool
middle Refl = True
