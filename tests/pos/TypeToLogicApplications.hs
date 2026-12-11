{-# LANGUAGE DataKinds, GADTs, ScopedTypeVariables, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicApplications where

import Data.Kind (Type)

data N = Z | S N
data At (n :: N) = At
data Equal a b where Refl :: Equal a a
data family D (n :: N)

-- Matching Refl gives f n ~ D m. A data family application can be
-- decomposed at nominal equality, so this also gives n ~ m.
{-@ index :: forall f n m. Equal (f n) (D m) -> {v:Bool | n == m} @-}
index :: forall (f :: N -> Type) n m. Equal (f n) (D m) -> Bool
index Refl = True

-- The two matches give f n ~ a and a ~ 'S m. Decomposing f n ~ 'S m
-- must recover n ~ m even though the head f was initially unknown.
{-@ recover :: forall f n m a. Equal (At (f n)) (At a) -> Equal (At a) (At ('S m))
            -> {v:Bool | n == m} @-}
recover :: forall (f :: N -> N) n m a. Equal (At (f n)) (At a) -> Equal (At a) (At ('S m)) -> Bool
recover Refl Refl = True
