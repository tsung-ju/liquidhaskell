{-# LANGUAGE DataKinds, GADTs, KindSignatures #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicExistential where

import Data.Proxy

data Some where
  Some :: Proxy (a :: Bool) -> Some

-- The two matches open independent existential indices. The calls to id
-- must still use the same type parameter as the relational signature.
{-@ relational keep ~ keep :: { s:Some -> x:a -> a ~ t:Some -> y:a -> a
                              | true :=> x == y :=> r1 s x == r2 t y } @-}
keep :: Some -> a -> a
keep (Some _) x = id x
