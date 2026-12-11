{-# LANGUAGE DataKinds, GADTs, KindSignatures #-}
{-@ LIQUID "--expect-error-containing=Constraint Check" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicIndependentIndices where

data Sing (a :: Bool) where
  Yes :: Sing 'True
  No  :: Sing 'False

data Some where
  Some :: Sing a -> Some

-- Some Yes and Some No witness different results. Evidence for their
-- independent existential indices must coexist in the mixed branches.
{-@ relational tag ~ tag :: { x:Some -> Int ~ y:Some -> Int | true :=> r1 x == r2 y } @-}
tag :: Some -> Int
tag (Some s) = case s of
  Yes -> 1
  No  -> 2
