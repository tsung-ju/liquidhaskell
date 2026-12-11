{-# LANGUAGE DataKinds, GADTs, ScopedTypeVariables, TypeOperators, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicIndices where

import qualified GHC.TypeNats as T

-- relay below uses the integer value of a sum at an arbitrary index.
{-@ define family (T.+) n m = n + m @-}

data N = Z | S N
data Vec (n :: N) a where
  Nil  :: Vec 'Z a
  Cons :: a -> Vec n a -> Vec ('S n) a

-- Constructor disjointness rules out the empty case.
peanoHead :: Vec ('S n) a -> a
peanoHead (Cons x _) = x

data At (n :: T.Nat) = At

{-@ nonnegative :: forall n. At n -> {v:Bool | 0 <= n} @-}
nonnegative :: forall (n :: T.Nat). At n -> Bool
nonnegative _ = True

data Step (a :: N) (b :: N) where
  Step :: Step ('S k) k

-- Two matches on the same successor must expose the same predecessor,
-- even if the index is cyclic.
{-@ predecessor :: forall a b c. Step a b -> Step a c -> {v:Bool | b ~~ c} @-}
predecessor :: Step a b -> Step a c -> Bool
predecessor Step Step = True

data Layer a = Leaf | Next a
data LayerVec (layer :: Layer N) where
  L0 :: LayerVec 'Leaf
  L1 :: LayerVec ('Next n)

layerHead :: LayerVec ('Next n) -> Bool
layerHead L1 = True

data Wrap (x :: Layer T.Nat) (n :: T.Nat) where
  W :: Wrap ('Next n) n

-- Decomposing a promoted constructor recovers its Nat argument.
{-@ wrapped :: forall n. Wrap _ n -> {v:Bool | n == 4} @-}
wrapped :: Wrap ('Next 4) n -> Bool
wrapped W = True

type family Size a :: T.Nat

{-@ assume value :: forall n. At n -> {v:Integer | v == n} @-}
value :: At n -> Integer
value _ = 0

{-@ residual :: {v:Integer | 0 <= v} @-}
residual :: Integer
residual = value (At @(Size Bool))

data Packed (n :: T.Nat) = Packed Integer
{-@ Packed :: forall n. {v:Integer | v == n} -> Packed n @-}

{-@ unpackTwo :: Packed _ -> {v:Integer | v == 2} @-}
unpackTwo :: Packed 2 -> Integer
unpackTwo (Packed x) = x

-- Applying relay instantiates the argument of p with a literal or a sum.
-- Passing the identity function lets us check that the result still
-- equals the index in both cases.
{-@ relay :: forall n <p :: Int -> Int -> Bool>.
      At n -> {v:Int | v == n} -> (j:Int -> Int<p j>) -> Int<p n> @-}
relay :: forall n. At n -> Int -> (Int -> Int) -> Int
relay _ i f = f i

{-@ two :: {v:Int | v == 2} @-}
two :: Int
two = relay @2 At 2 id

{-@ plusOne :: forall n. At n -> x:{v:Int | v == n + 1} -> {v:Int | v == x} @-}
plusOne :: forall n. At n -> Int -> Int
plusOne _ x = relay @(n T.+ 1) At x id
