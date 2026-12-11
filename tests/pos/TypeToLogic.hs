{-# LANGUAGE AllowAmbiguousTypes  #-}
{-# LANGUAGE DataKinds            #-}
{-# LANGUAGE GADTs                #-}
{-# LANGUAGE ImpredicativeTypes   #-}
{-# LANGUAGE ScopedTypeVariables  #-}
{-# LANGUAGE TypeApplications     #-}
{-# LANGUAGE TypeFamilyDependencies #-}
{-# LANGUAGE UndecidableInstances #-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogic where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import GHC.TypeLits (Nat, Symbol)

data Equal a b where
  Refl :: Equal a a

data At (n :: Nat) a = At

-- The two matches identify f with both At n and At m. Recovering the
-- indices requires decomposing the heads of applications of an unknown f.
{-@ heads :: forall n m f a b. Equal (f a) (At n b)
          -> Equal (f a) (At m b) -> {v:Bool | n ~~ m} @-}
heads :: forall n m (f :: Type -> Type) a b.
         Equal (f a) (At n b) -> Equal (f a) (At m b) -> Bool
heads Refl Refl = True

type family Choose a :: Type -> Type
type instance Choose Bool = Maybe

-- The final argument to a saturated family result is matchable.
{-@ arguments :: forall n m x y. Equal (Choose x (At n Bool)) (Choose y (At m Bool))
              -> {v:Bool | n ~~ m} @-}
arguments :: forall n m x y. Equal (Choose x (At n Bool)) (Choose y (At m Bool)) -> Bool
arguments Refl = True

-- Both components of a matchable application can be observed directly,
-- without a Functor constraint or an extensionality flag.
{-@ split :: forall f g a b. Equal (f a) (g b)
          -> {v:Bool | (f ~~ g) && (a ~~ b)} @-}
split :: forall (h :: Type -> Type) i c d. Equal (h c) (i d) -> Bool
split Refl = True

type Alias a = Maybe a

{-@ alias :: forall a b. Equal (Alias a) (Maybe b) -> {v:Bool | a ~~ b} @-}
alias :: Equal (Alias a) (Maybe b) -> Bool
alias Refl = True

-- Explicit type applications supply the two types compared by the refinement.
{-@ equalTypes :: forall a b. x:Proxy a -> y:Proxy b -> {v:() | a ~~ b} -> () @-}
equalTypes :: forall a b. Proxy a -> Proxy b -> () -> ()
equalTypes _ _ _ = ()

{-@ differentTypes :: forall a b. Proxy a -> Proxy b -> {v:() | a /= b} -> () @-}
differentTypes :: Proxy a -> Proxy b -> () -> ()
differentTypes _ _ _ = ()

constructors :: ()
constructors = differentTypes (Proxy @Bool) (Proxy @Int) ()

type family Inspect (f :: Type -> Type) where
  Inspect Maybe = Bool
  Inspect f     = Char

closedFamily :: ()
closedFamily = equalTypes (Proxy @(Inspect Maybe)) (Proxy @Bool) ()

-- A nullary family has no application node. Its head must still be able to
-- denote the ordinary type selected by GHC.
type family Default :: Type where
  Default = Int

nullaryFamily :: ()
nullaryFamily = equalTypes @Default @Int Proxy Proxy ()

openFamily :: ()
openFamily = equalTypes (Proxy @(Choose Bool Int)) (Proxy @(Maybe Int)) ()

-- Family applications respect equality of inputs even when both are stuck.
forward :: forall (x :: Type) y. Equal x y -> ()
forward Refl = equalTypes (Proxy @(Choose x Int)) (Proxy @(Choose y Int)) ()

type family Key a b c = r | r -> a c

-- Neither call reduces. The result determines the first and third arguments.
{-@ recover :: forall a b c x y z. Equal (Key a b c) (Key x y z)
            -> {v:Bool | a ~~ x && c ~~ z} @-}
recover :: forall a b c x y z. Equal (Key a b c) (Key x y z) -> Bool
recover Refl = True

data Flag = Off | On

{-@ promoted :: forall f g a b. Equal (f a) (g b) -> {v:Bool | a ~~ b} @-}
promoted :: forall (f :: Flag -> Type) (g :: Flag -> Type) a b. Equal (f a) (g b) -> Bool
promoted Refl = True

data Label (s :: Symbol) = Label

{-@ symbolIndex :: forall s. Equal (Label s) _ -> {v:Bool | s ~~ "hello"} @-}
symbolIndex :: forall s. Equal (Label s) (Label "hello") -> Bool
symbolIndex Refl = True

-- These symbols have distinct GHC identities even if a solver interprets
-- the backslash sequence as an SMT Unicode escape.
symbolIdentity :: ()
symbolIdentity = differentTypes @(Label "\\u{61}") @(Label "a") Proxy Proxy ()

-- The two nested foralls are alpha-equivalent after substituting equal captures.
rankN :: forall (x :: Type) y. Equal x y -> ()
rankN Refl = equalTypes @(forall a. a -> x) @(forall b. b -> y) Proxy Proxy ()

-- Instantiating both sides at Int gives equal arrows with results x and y.
inverse :: forall x y. Equal (forall a. a -> x) (forall b. b -> y) -> ()
inverse Refl = equalTypes @x @y Proxy Proxy ()

differentResults :: ()
differentResults = differentTypes @(forall a. a -> Int) @(forall b. b -> Bool) Proxy Proxy ()

-- x is fixed before a is introduced. The second type still depends on a
-- after binding b, so x cannot stand for its inner forall.
noCapture :: forall x. Proxy x -> ()
noCapture _ = differentTypes @(forall (a :: Type). x) @(forall a b. (a, b)) Proxy Proxy ()

type family Unknown x :: Type

-- Even while Unknown x is stuck, it is independent of a.
closedCall :: forall x. Proxy x -> ()
closedCall _ = differentTypes @(forall (a :: Type). Unknown x) @(forall a. Maybe a) Proxy Proxy ()

-- The refinement on the higher-rank argument is checked and instantiated.
{-@ higherRank :: (forall a b. Proxy a -> Proxy b -> {v:() | a ~~ b} -> ()) -> () @-}
higherRank :: (forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()) -> ()
higherRank k = k (Proxy @Bool) (Proxy @Bool) ()

viaHigherRank :: ()
viaHigherRank = higherRank equalTypes

data Tagged (flag :: Flag) = Tagged

flags :: ()
flags = differentTypes (Proxy @(Tagged 'Off)) (Proxy @(Tagged 'On)) ()

data Letter (c :: Char) = Letter

letters :: ()
letters = differentTypes (Proxy @(Letter 'a')) (Proxy @(Letter 'b')) ()

-- A stuck call to Sample must leave the unrelated Grow equation alone.
type family Grow a where
  Grow a = Grow (a, a)

type family Sample a where
  Sample Bool = Grow Int

bounded :: forall a. Proxy a -> ()
bounded _ = equalTypes @(Sample a) @(Sample a) Proxy Proxy ()
