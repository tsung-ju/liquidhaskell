{-# LANGUAGE DataKinds, GADTs, KindSignatures, TypeFamilies, ScopedTypeVariables, UndecidableInstances #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
module TypeToLogicPromotedCycle where

import Data.Proxy

data N = Z | S N

type family F (a :: Bool) (b :: Bool) :: N where
  F 'True b = 'S (F b b)

data Step (x :: N) (y :: N) where
  Step :: Step ('S n) n

data IsTrue (x :: Bool) where
  Yes :: IsTrue 'True

step :: IsTrue a -> Proxy b -> Step (F a b) (F b b)
step Yes _ = Step

-- When b is True, step gives Step n n. The constructor of Step
-- exposes a successor, but its predecessor need not be finite.
{-@ predecessor :: forall a b. Step a b -> {v:Bool | a /= b} @-}
predecessor :: Step a b -> Bool
predecessor Step = True

{-@ use :: IsTrue b -> {v:Bool | v == False} @-}
use :: forall b. IsTrue b -> Bool
use x = predecessor (step x (Proxy :: Proxy b))
