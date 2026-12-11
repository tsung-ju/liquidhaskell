{-# LANGUAGE DataKinds, KindSignatures, RankNTypes, ScopedTypeVariables, TypeApplications #-}
module TypeToLogicCompatibility where

import Data.Proxy
import GHC.TypeNats (Nat)

-- Without --type-to-logic, family is a term and both refinements refer
-- to the integer argument, even under forall x.
{-@ define family X = X @-}
family :: Int -> Int
family x = x

{-@ apply :: x:Int -> (forall x. Proxy x -> {v:Int | v == x}) -> {v:Int | v == x} @-}
apply :: Int -> (forall x. Proxy x -> Int) -> Int
apply _ k = k (Proxy :: Proxy Bool)

-- A Nat index still has its legacy integer sort as an argument to p.
data At (n :: Nat) = At

{-@ relay :: forall n <p :: Int -> Int -> Bool>.
      At n -> {v:Int | v == n} -> (j:Int -> Int<p j>) -> Int<p n> @-}
relay :: forall (n :: Nat). At n -> Int -> (Int -> Int) -> Int
relay _ i f = f i

two :: (Int -> Int) -> Int
two f = relay @2 At 2 f
