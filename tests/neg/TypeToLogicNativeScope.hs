{-# LANGUAGE DataKinds, GADTs, KindSignatures, ScopedTypeVariables #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicNativeScope where

import Data.Proxy
import GHC.TypeNats

data Witness (n :: Nat) where
  Zero :: Witness 0
  Any :: Proxy n -> Witness n

{-@ unsound :: forall n. Witness n -> {v:Bool | n == 0} @-}
unsound :: forall n. Witness n -> Bool
unsound Zero = True
unsound (Any _) = False
