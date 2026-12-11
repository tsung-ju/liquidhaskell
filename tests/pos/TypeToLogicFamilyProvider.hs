{-# LANGUAGE DataKinds, TypeFamilies, TypeOperators, UndecidableInstances #-}
module TypeToLogicFamilyProvider (Open, Closed, Twice, Step) where

import Data.Kind (Type)
import qualified GHC.TypeNats as N

-- Importers can add instances after this directive has been serialized.
{-@ reflect family Open @-}
type family Open (f :: Type -> Type) :: Type

-- A module pragma also applies to the declaration above it.
{-@ LIQUID "--type-to-logic" @-}

type family Closed a where
  Closed [a] = a

{-@ define family Twice n = n + n @-}
type family Twice (n :: N.Nat) :: N.Nat where
  Twice n = n N.+ n

{-@ define family Step n = {v | n <= v && v <= n + 1} @-}
type family Step (n :: N.Nat) :: N.Nat where
  Step 0 = 0
  Step n = n N.+ 1
