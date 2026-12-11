{-# LANGUAGE AllowAmbiguousTypes, DataKinds, KindSignatures, RankNTypes, TypeApplications #-}
{-@ LIQUID "--expect-error-containing=Unmatched quantified type variable" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicAmbiguousBinder where

import GHC.TypeLits (Nat)

data N (n :: Nat) = N

-- Neither phantom parameter identifies the inner n. Dropping it would let
-- the outer n == 0 discharge the precondition at the two arguments 1 and 1.
{-@ bad :: forall n. N n -> {z:() | n == 0}
        -> (forall n. {u:() | n == 0} -> ()) -> () @-}
bad :: forall n. N n -> () -> (forall (m :: Nat) (k :: Nat). () -> ()) -> ()
bad _ _ k = k @1 @1 ()
