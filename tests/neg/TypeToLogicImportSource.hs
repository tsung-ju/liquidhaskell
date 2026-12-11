{-# LANGUAGE NoPolyKinds, RankNTypes, TypeApplications #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicImportSource where

import Data.Proxy

-- The callback would have to prove that Int and Bool are the same type.
{-@ use :: x:Int -> y:Int -> (forall x y. Proxy x -> Proxy y -> {v:Int | x ~~ y}) -> {v:() | False} @-}
use :: Int -> Int -> (forall x y. Proxy x -> Proxy y -> Int) -> ()
use _ _ k = case k @Int @Bool Proxy Proxy of
  0 -> ()
  _ -> ()
