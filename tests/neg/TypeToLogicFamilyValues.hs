{-# LANGUAGE DataKinds, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyValues where

import qualified GHC.TypeNats as N

data At (n :: N.Nat) = At

{-@ assume value :: forall n. At n -> {v:Integer | v == n} @-}
value :: At n -> Integer
value _ = 0

{-@ define family (N.-) n m = {r | m <= n => r == n - m} @-}

-- Underflow leaves the integer value unspecified, even at a concrete call.
{-@ underflow :: {v:Integer | v == 0} @-}
underflow :: Integer
underflow = value (At @(0 N.- 1))

-- Knowing the integer value of the first argument is insufficient
-- to match the type literal in Keep, at either result kind.
{-@ reflect family Keep @-}
type family Keep (n :: N.Nat) (a :: k) :: k where
  Keep 0 a = a

{-@ naturalAt :: forall m n. At m -> At n -> {u:() | m == 0} -> {v:Integer | v == n} @-}
naturalAt :: forall m n. At m -> At n -> () -> Integer
naturalAt _ _ _ = value (At @(Keep m n))

data Flag (b :: Bool) = Flag

{-@ same :: forall a b. Flag a -> Flag b -> {u:() | a ~~ b} -> () @-}
same :: Flag a -> Flag b -> () -> ()
same _ _ _ = ()

{-@ booleanAt :: forall m. At m -> {u:() | m == 0} -> () @-}
booleanAt :: forall m. At m -> () -> ()
booleanAt _ _ = same (Flag @(Keep m 'True)) (Flag @'True) ()
