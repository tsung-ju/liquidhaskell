{-# LANGUAGE DataKinds, TypeApplications, TypeFamilies, TypeOperators, UndecidableInstances #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicStuckFamily where

import GHC.TypeNats (Nat, type (+))

data One = Only
type family U :: One where

-- GHC stops at F U. Matching on the single value of One would instead
-- let PLE derive F U = 1 + F U, which makes any goal provable.
{-@ reflect family F @-}
type family F (x :: One) :: Nat where
  F 'Only = 1 + F U

data At (n :: Nat) = At

{-@ use :: forall n. At n -> {v:Bool | v || n == 1} @-}
use :: At n -> Bool
use _ = True

{-@ bad :: {v:Bool | not v} @-}
bad :: Bool
bad = use (At @(F U))
