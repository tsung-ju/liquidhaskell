{-# LANGUAGE GADTs #-}

{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicCyclicEquality where

data Equal a b where
  Refl :: Equal a a

-- Together the two hypotheses say that a equals Maybe a. A recursive family
-- equation can have this shape, so a finite-tree occurs check is too strong.
{-@ occurs :: forall a b. Equal a (Maybe b) -> {u:() | a ~~ b} -> {v:Bool | false} @-}
occurs :: Equal a (Maybe b) -> () -> Bool
occurs Refl _ = True
