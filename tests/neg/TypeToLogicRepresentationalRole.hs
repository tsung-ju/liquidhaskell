{-# LANGUAGE GADTs, ScopedTypeVariables #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicRepresentationalRole where

import Data.Type.Coercion (Coercion(..))

-- At representational role a newtype can equal its representation.
{-@ nominal :: forall a b. Coercion a b -> {v:Bool | a ~~ b} @-}
nominal :: forall a b. Coercion a b -> Bool
nominal Coercion = True
