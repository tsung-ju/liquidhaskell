{-# LANGUAGE GADTs, PolyKinds, ScopedTypeVariables, TypeApplications, TypeOperators #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
module TypeToLogicCaseScope where

import Data.Coerce (Coercible, coerce)
import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import Data.Type.Equality ((:~~:)(HRefl))

data Choice (a :: Type) b where
  Same :: (a ~ b) => Choice a b
  Other :: Choice a b

-- The first branch projects the dictionary. The second has no proof.
{-@ choose :: forall a b. Choice a b -> a -> b -> {v:b | a ~~ b} @-}
choose :: forall a b. Choice a b -> a -> b -> b
choose Same x _ = x
choose Other _ y = y

-- The case inside the lazy field can still select Other.
{-@ delayed :: forall a b. Choice a b -> a -> b -> {v:Maybe b | a ~~ b} @-}
delayed :: forall a b. Choice a b -> a -> b -> Maybe b
delayed d x y = Just (case d of Same -> x; Other -> y)

-- An unused dictionary introduces no case binder.
{-@ unused :: forall a b. a -> b -> {v:a | a ~~ b} @-}
unused :: forall a b. (a ~ b) => a -> b -> a
unused x _ = x

-- The selector for Coercible produces only a representational coercion.
{-@ convert :: forall a b. a -> {v:b | a ~~ b} @-}
convert :: forall a b. Coercible a b => a -> b
convert x = coerce x

{-@ acrossKinds :: forall k l a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
acrossKinds :: forall k l (a :: k) (b :: l). Proxy a -> Proxy b -> () -> ()
acrossKinds _ _ _ = ()

-- A wildcard leaves the heterogeneous equality witness unevaluated.
unforced :: forall k l (a :: k) (b :: l). (a :~~: b) -> ()
unforced _ = acrossKinds @k @l @a @b Proxy Proxy ()

{-@ different :: forall k l a b. Proxy a -> Proxy b -> {u:() | a /= b} -> () @-}
different :: forall k l (a :: k) (b :: l). Proxy a -> Proxy b -> () -> ()
different _ _ _ = ()

-- The two kind variables can agree. HRefl must leave the branch consistent.
wrong :: forall k l (a :: k) (b :: l). (a :~~: b) -> ()
wrong HRefl = different @k @l @a @b Proxy Proxy ()

self :: forall (g :: Type -> Type -> Type). Proxy g -> ()
self _ = different (Proxy @(g Type)) (Proxy @(g Type)) ()

-- Both sides are ordinary applications. Taking g = (,) refutes the claim.
ordinary :: forall (g :: Type -> Type -> Type). Proxy g -> ()
ordinary _ = different (Proxy @((,) Type)) (Proxy @(g Type)) ()

-- Both heads have kind forall k. k -> Type, so g can be Proxy itself.
polymorphic :: forall (g :: forall k. k -> Type). Proxy (g @Type) -> ()
polymorphic _ = different (Proxy @(Proxy :: Type -> Type)) (Proxy @(g @Type)) ()
