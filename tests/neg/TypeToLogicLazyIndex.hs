{-# LANGUAGE DataKinds, GADTs, KindSignatures #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
module TypeToLogicLazyIndex where

data N = Z | S N
data Singleton (n :: N) where
  SZ :: Singleton 'Z
  SS :: Singleton n -> Singleton ('S n)

data Step (a :: N) (b :: N) where
  Step :: Step ('S k) k

-- Matching SS forces only the outer constructor. Its argument can
-- still be an infinite chain, so the index might equal its own tail.
{-@ distinct :: forall a b. Step a b -> Singleton b -> {v:Bool | a /= b} @-}
distinct :: Step a b -> Singleton b -> Bool
distinct Step SZ = True
distinct Step (SS _) = True
