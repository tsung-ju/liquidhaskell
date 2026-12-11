{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE KindSignatures      #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications    #-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicBinderNames where

import Data.Kind (Type)
import GHC.TypeLits (Nat)

data P a = P

-- The Liquid b belongs to the first Haskell parameter. The middle Haskell
-- parameter has the same spelling but has no occurrences in the signature.
{-@ same :: forall b c. P b -> P c -> {u:() | b ~~ c} -> () @-}
same :: forall a (b :: Type) c. P a -> P c -> () -> ()
same _ _ _ = ()

topLevel :: ()
topLevel = same @Bool @Int @Bool P P ()

data H (f :: Type -> Type) = H

{-@ higherRank :: (forall h g. H h -> H g -> {u:() | h ~~ g} -> ()) -> () @-}
higherRank :: (forall (h :: Type -> Type) f g. H f -> H g -> () -> ()) -> ()
higherRank k = k @[] @Maybe @Maybe H H ()

data N (n :: Nat) = N

-- In the result n refers to the term argument.
{-@ shadowTerm :: forall n. N n -> n:Int -> {v:Int | v == n} @-}
shadowTerm :: forall n. N n -> Int -> Int
shadowTerm _ x = x

-- The inner n shadows the outer n, while m is captured from the outside.
{-@ shadowType :: forall n m. N n -> N m
               -> (forall n. N n -> {u:() | n == m} -> ()) -> () @-}
shadowType :: forall x y. N x -> N y -> (forall z. N z -> () -> ()) -> ()
shadowType _ _ k = k (N @y) ()

-- The inner n occurs only in a refinement. Its declaration identifies which
-- of the two Haskell parameters the specification means.
{-@ declared :: forall n. N n -> (forall n. {u:() | n == 0} -> ()) -> () @-}
declared :: forall n. N n -> (forall (ignored :: Nat) (n :: Nat). () -> ()) -> ()
declared _ k = k @1 @0 ()

-- The tuple's abstract refinement mentions the class parameter. Its type
-- must follow that parameter when building the dictionary worker.
class (Eq a, Show a) => SplitPair a where
  splitPair :: a -> (a, a)
