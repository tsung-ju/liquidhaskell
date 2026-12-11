{-# LANGUAGE DataKinds, KindSignatures, ScopedTypeVariables #-}
{-@ LIQUID "--expect-error-containing=requires --type-to-logic" @-}
module TypeToLogicImport where

import GHC.TypeNats (Nat)
import TypeToLogicImportSource

data N (n :: Nat) = N

-- The callback quantifies its own x and y. The client's equal Nat
-- indices cannot discharge its obligation for every pair of types.
{-@ bad :: forall x y. N x -> N y -> {u:() | x == y} -> {v:() | False} @-}
bad :: forall (x :: Nat) (y :: Nat). N x -> N y -> () -> ()
bad _ _ _ = use 0 1 (\_ _ -> 0)
