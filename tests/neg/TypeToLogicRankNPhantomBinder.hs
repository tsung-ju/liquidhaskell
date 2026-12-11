{-# LANGUAGE AllowAmbiguousTypes, KindSignatures, RankNTypes, TypeApplications #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicRankNPhantomBinder where

import Data.Kind (Type)

data H (f :: Type -> Type) = H

{-@ bad :: (forall h g. H h -> H g -> {u:() | h ~~ g} -> ()) -> () @-}
bad :: (forall (h :: Type -> Type) f g. H f -> H g -> () -> ()) -> ()
bad k = k @Maybe @[] @Maybe H H ()
