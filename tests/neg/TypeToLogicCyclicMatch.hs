{-# LANGUAGE GADTs, ImpredicativeTypes, ScopedTypeVariables, TypeApplications, TypeFamilies #-}

{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicCyclicMatch where

import Data.Proxy (Proxy(..))

data Equal a b where
  Refl :: Equal a a

{-@ reflect family Same @-}
type family Same a b where
  Same a a = Int
  Same a b = Bool

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- Comparing the arguments of the two Maybe applications brings PLE
-- back to the original pair. Disequality alone cannot establish the
-- constructor mismatch needed to select the second equation.
{-@ cyclic :: forall a b x y. Equal a (Maybe x) -> Equal b (Maybe y)
           -> {u:() | a ~~ x && b ~~ y && not (a ~~ b)} -> () @-}
cyclic :: forall a b x y. Equal a (Maybe x) -> Equal b (Maybe y) -> () -> ()
cyclic Refl Refl _ = same @(Same a b) @Bool Proxy Proxy ()

-- Comparing either pair leads back to (a,b) through the first field
-- and to (c,d) through the second. Neither path exposes a mismatch.
{-@ branching :: forall a b c d x y p q.
      Equal a (Either x y) -> Equal b (Either p q) -> Equal c (x,y) -> Equal d (p,q) ->
      {u:() | a ~~ x && b ~~ p && c ~~ y && d ~~ q && not (a ~~ b) && not (c ~~ d)} -> () @-}
branching :: forall a b c d x y p q.
             Equal a (Either x y) -> Equal b (Either p q) -> Equal c (x,y) -> Equal d (p,q) -> () -> ()
branching Refl Refl Refl Refl _ = same @(Same a b) @Bool Proxy Proxy ()

-- Descending into both bodies revisits the same pair at a greater
-- depth. There is no mismatch between the two local variables.
cyclicBodies :: forall a b. Proxy a -> Proxy b -> ()
cyclicBodies _ _ = check @a @b @(forall x. (a, x)) @(forall y. (b, y)) @(Same a b) @Bool
                         Proxy Proxy Proxy Proxy Proxy Proxy ()

{-@ check :: forall a b x y p q. Proxy a -> Proxy b -> Proxy x -> Proxy y -> Proxy p -> Proxy q
          -> {u:() | a ~~ x && b ~~ y && not (a ~~ b) => p ~~ q} -> () @-}
check :: forall a b x y p q. Proxy a -> Proxy b -> Proxy x -> Proxy y -> Proxy p -> Proxy q -> () -> ()
check _ _ _ _ _ _ _ = ()
