{-# LANGUAGE DataKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyRepeated where

import Data.Type.Equality
import GHC.TypeNats (Nat)

type family U :: Nat -> Nat
{-@ reflect family Same @-}
type family Same (x :: Nat) (y :: Nat) :: Bool where
  Same a a = 'True
  Same a b = 'False

data At (n :: Nat) = At
data B (b :: Bool) = B

{-@ check :: forall a b. B a -> B b -> {u:() | a ~~ b} -> () @-}
check :: B a -> B b -> () -> ()
check _ _ _ = ()

-- U 0 and U 1 are distinct applications even if their integers agree.
apart :: Same (U 0) (U 1) :~: 'False
apart = Refl

{-@ bad :: forall x y. At x -> At y -> {u:() | x == y} -> () @-}
bad :: forall x y. At x -> At y -> () -> ()
bad _ _ _ = check (B @(Same x y)) (B @'True) ()

{-@ reflect family Forward @-}
type family Forward (flag :: Bool) (x :: Nat) (y :: Nat) :: Bool where
  Forward 'True x y = Same x y

-- Forward must pass the original type arguments to Same.
{-@ indirect :: forall x y. At x -> At y -> {u:() | x == y} -> () @-}
indirect :: forall x y. At x -> At y -> () -> ()
indirect _ _ _ = check (B @(Forward 'True x y)) (B @'True) ()
