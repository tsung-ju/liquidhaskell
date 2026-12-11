{-# LANGUAGE DataKinds, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=ill-sorted family definition" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilySort where

import GHC.TypeNats (Nat)

type family Amount (flag :: Bool) :: Nat
{-@ define family Amount flag = flag @-}
