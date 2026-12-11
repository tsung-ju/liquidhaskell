{-# LANGUAGE AllowAmbiguousTypes, DataKinds, GADTs, ScopedTypeVariables, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyArgument where

data N = Z | S N
data At (n :: N) = At
data Equal a b where Refl :: Equal a a

type family T (n :: N) where
  T n = 'S 'Z

-- T n ~ 'S m fixes m to 'Z and leaves n unconstrained.
{-@ bad :: forall n m. Equal (At (T n)) (At ('S m)) -> {v:Bool | n == m} @-}
bad :: forall n m. Equal (At (T n)) (At ('S m)) -> Bool
bad Refl = True
