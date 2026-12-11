{-# LANGUAGE DataKinds, GADTs, KindSignatures, ScopedTypeVariables, TypeOperators #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicForcedEquality where

import GHC.TypeNats (Nat)

-- GHC projects the equality dictionary with a case on eq_sel.
-- Its DEFAULT alternative has no fields to carry the coercion.
{-@ transport :: forall a b. a -> {v:b | a ~~ b} @-}
transport :: forall a b. (a ~ b) => a -> b
transport x = x

data At (n :: Nat) = At

-- The nominal equality must also imply equality of the Nat values.
{-@ atIndex :: forall n m. At n -> {v:At m | n == m} @-}
atIndex :: forall n m. (n ~ m) => At n -> At m
atIndex x = x
