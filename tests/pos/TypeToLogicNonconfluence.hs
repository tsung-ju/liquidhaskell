{-# LANGUAGE TypeApplications, TypeFamilies, UndecidableInstances #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicNonconfluence where

import Data.Proxy

-- Adapted from Figure 7 of Eisenberg et al., Closed Type Families
-- with Overlapping Equations. No two family equations overlap.
{-@ reflect family Start @-}
type family Start where
  Start = Grow Start

{-@ reflect family Grow @-}
type family Grow a where
  Grow a = Same a (Grow a)

{-@ reflect family Same @-}
type family Same a b where
  Same a a = Int

{-@ agree :: forall x a b. Proxy x -> Proxy a -> Proxy b -> {u:() | a ~~ b && x ~~ b} -> () @-}
agree :: Proxy x -> Proxy a -> Proxy b -> () -> ()
agree _ _ _ _ = ()

-- Start equals Grow Start, so Same Start (Grow Start) equals Int.
-- Congruence then gives Grow Int ~ Int. Unfolding Grow Int alone
-- would just give Same Int (Grow Int) and revisit the same call.
commonAncestor :: ()
commonAncestor = agree @Start @(Grow Int) @Int (Proxy @Start) (Proxy @(Grow Int)) (Proxy @Int) ()
