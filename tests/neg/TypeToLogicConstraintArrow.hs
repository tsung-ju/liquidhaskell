{-# LANGUAGE ImpredicativeTypes, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicConstraintArrow where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ reflect family Argument @-}
type family Argument (t :: Type) :: Type where
  Argument (f x) = x
  Argument t     = Bool

-- GHC reduces this call to Bool. Splitting the constraint arrow as
-- an application would also let PLE derive Int from the first equation.
bad :: forall a. Proxy a -> ()
bad _ = same @(Argument (Eq a => Int)) @Int Proxy Proxy ()
