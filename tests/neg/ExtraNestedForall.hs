{-# LANGUAGE RankNTypes #-}
{-@ LIQUID "--expect-error-containing=Specified type does not refine Haskell type" @-}
module ExtraNestedForall where

-- Reject the extra b while plugging. Otherwise applying f leaves an
-- unexpected forall where constraint generation expects a function.
{-@ caller :: (forall a b. a -> Int) -> Int @-}
caller :: (forall a. a -> Int) -> Int
caller f = f ()
