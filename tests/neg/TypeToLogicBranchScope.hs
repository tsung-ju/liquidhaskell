{-# LANGUAGE GADTs, KindSignatures, ScopedTypeVariables, TypeOperators #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicBranchScope where

import Data.Kind (Type)
import Data.Type.Equality ((:~:))

data Witness a b where
  Same :: Witness a a
  Unknown :: (a :~: b) -> Witness a b

-- The second alternative can contain an unevaluated equality witness.
-- Only the Same branch has established equality.
{-@ escapes :: forall f g a b. Witness (f a) (g b) -> {v:Bool | f ~~ g} @-}
escapes :: forall (f :: Type -> Type) g a b. Witness (f a) (g b) -> Bool
escapes Same = True
escapes (Unknown _) = False
