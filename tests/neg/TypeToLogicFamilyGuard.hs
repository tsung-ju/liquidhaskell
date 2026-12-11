{-# LANGUAGE DataKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--ple-with-undecided-guards" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyGuard where

import Data.Proxy
import qualified GHC.TypeNats as N

{-@ define family (N.-) n m = {v | m <= n => v == n - m} @-}
{-@ reflect family Pick @-}
type family Pick (n :: N.Nat) where
  Pick 0 = Int
  Pick n = Bool

{-@ same :: forall a b. Proxy a -> Proxy b -> {v:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- Underflow has no GHC reduction. Giving it -1 contradicts its Nat kind,
-- and defaulting to 0 would incorrectly select the first equation of Pick.
underflow :: ()
underflow = same @(Pick (0 N.- 1)) @Int Proxy Proxy ()

-- With n unknown the first equation might still apply.
unknown :: forall (n :: N.Nat). Proxy n -> ()
unknown _ = same @(Pick n) @Bool Proxy Proxy ()

-- The first equation of Coincide requires both arguments to be the same type.
{-@ reflect family Coincide @-}
type family Coincide a b where
  Coincide x x = Int
  Coincide x y = Bool

nonlinear :: forall a b. Proxy a -> Proxy b -> ()
nonlinear _ _ = same @(Coincide a b) @Int Proxy Proxy ()

-- Unrelated stuck calls can still become Int and Bool respectively.
type family Unknown x
{-@ reflect family Choose @-}
type family Choose a b where
  Choose Int Bool = Char
  Choose a b = Double

unrelated :: forall a b. Proxy a -> Proxy b -> ()
unrelated _ _ = same @(Choose (Unknown a) (Unknown b)) @Double Proxy Proxy ()

-- Exhausting the SMT Bool sort cannot decide the head of this stuck call.
type family Stuck :: Bool
{-@ reflect family Both @-}
type family Both (b :: Bool) where
  Both 'True  = Int
  Both 'False = Int

stuckBoolean :: ()
stuckBoolean = same @(Both Stuck) @Int Proxy Proxy ()

-- The integer value is zero, but GHC cannot reduce Index - Index to
-- the type literal 0, so neither equation of Pick is available.
type family Index :: N.Nat

stuckZero, stuckOther :: ()
stuckZero  = same @(Pick (Index N.- Index)) @Int Proxy Proxy ()
stuckOther = same @(Pick (Index N.- Index)) @Bool Proxy Proxy ()

-- Only the first conjunct has a premise. It must not become an
-- assumption for the second, even though both use the same family call.
{-@ separate :: forall a b c. Proxy a -> Proxy b -> Proxy c
             -> {u:() | (a ~~ b => c ~~ b) && c ~~ b} -> () @-}
separate :: forall a b c. Proxy a -> Proxy b -> Proxy c -> () -> ()
separate _ _ _ _ = ()

sibling :: forall a. Proxy a -> ()
sibling _ = separate @a @Int @(Coincide a Int) Proxy Proxy Proxy ()
