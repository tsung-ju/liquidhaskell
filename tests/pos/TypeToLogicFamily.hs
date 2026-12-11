{-# LANGUAGE DataKinds, GADTs, ImpredicativeTypes, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators, UndecidableInstances #-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamily where

import Data.IntSet (IntSet)
import Data.Kind (Type)
import GHC.Exts (Item)
import qualified TypeToLogicFamilyProvider as Lib
import Data.Proxy
import GHC.TypeLits (Symbol)
import qualified GHC.TypeNats as N

data Equal a b where Refl :: Equal a a
{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ reflect family Inspect @-}
type family Inspect (f :: Type -> Type) where
  Inspect Maybe = Bool
  Inspect f = Char

inspect :: forall (f :: Type -> Type) (a :: Type). Equal (f a) (Maybe Int) -> ()
inspect Refl = same @(Inspect f) @Bool Proxy Proxy ()

-- The match exposes the imported Item instance for IntSet.
{-@ reflect family Item @-}
importedFamily :: forall a. Equal a IntSet -> ()
importedFamily Refl = same @(Item a) @Int Proxy Proxy ()

{-@ reflect family Element @-}
type family Element (t :: Type) :: Type where
  Element [a] = a

element :: forall t a. Equal t [a] -> Proxy a -> ()
element Refl _ = same @(Element t) @a Proxy Proxy ()

data Row (xs :: [(Symbol, Type)]) = Row
type Entry s a xs = Row ('(s, a) ': xs)

{-@ reflect family Field @-}
type family Field (xs :: [(Symbol, Type)]) :: Type where
  Field ('(s, a) ': xs) = a

-- Field xs is stuck until the match exposes both the cons and the pair.
field :: forall xs s a ys. Equal (Row xs) (Entry s a ys) -> ()
field Refl = same @(Field xs) @a Proxy Proxy ()

-- The earlier equation requires different types at the two positions.
-- Refl establishes that the subjects are equal only inside the branch.
{-@ reflect family Choose @-}
type family Choose a b where
  Choose Int Bool = Char
  Choose a b = Double

shared :: forall (a :: Type) b. Equal a b -> ()
shared Refl = same @(Choose a b) @Double Proxy Proxy ()

{-@ reflect family Nested @-}
type family Nested a where
  Nested (Either Int Bool) = Char
  Nested a = Double

sharedField :: forall a t. Equal a (Either t t) -> ()
sharedField Refl = same @(Nested a) @Double Proxy Proxy ()

-- The same guard must also let PLE select the first equation.
firstEquation :: forall a. Equal a (Either Int Bool) -> ()
firstEquation Refl = same @(Nested a) @Char Proxy Proxy ()

data Peano = Z | S Peano
data At (n :: N.Nat) = At

{-@ reflect family Pick @-}
type family Pick (n :: N.Nat) :: Type where
  Pick 0 = Char
  Pick n = Bool

-- Knowing that n is the type literal 1 rules out the first equation of Pick.
literal :: forall n. Equal (At n) (At 1) -> ()
literal Refl = same @(Pick n) @Bool Proxy Proxy ()

data Witness (n :: Peano) where
  Next :: Witness n -> Witness ('S n)

{-@ reflect family Depth @-}
type family Depth n where
  Depth 'Z = 0
  Depth ('S k) = 1 N.+ Depth k

{-@ assume value :: forall n. At n -> {v:Integer | v == n} @-}
value :: At n -> Integer
value _ = 0

{-@ check :: n:Integer -> {v:Integer | v == n + 1} -> () @-}
check :: Integer -> Integer -> ()
check _ _ = ()

depth :: forall n. Witness n -> ()
depth (Next (_ :: Witness k)) = check (value (At @(Depth k))) (value (At @(Depth n)))

{-@ define family (N.+) n m = n + m @-}
{-@ define family (N.-) n m = {v | m <= n => v == n - m} @-}

-- Instantiating the outer kind changes the sorts of both quantified type variables.
-- Their occurrences also appear below the kind-polymorphic Proxy constructor.
{-@ kindEqual :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
kindEqual :: forall k (a :: k) (b :: k). Proxy a -> Proxy b -> () -> ()
kindEqual _ _ _ = ()

polyNat :: forall (n :: N.Nat). At n -> ()
polyNat _ = kindEqual @N.Nat @(n N.+ 1) @(1 N.+ n) Proxy Proxy ()

polySymbol :: ()
polySymbol = kindEqual @Symbol @"ok" @"ok" Proxy Proxy ()

{-@ two :: {v:Integer | v == 2} -> () @-}
two :: Integer -> ()
two _ = ()

diff :: forall n. At n -> ()
diff _ = two (value (At @((n N.+ 2) N.- n)))

{-@ reflect family Copy @-}
type family Copy (n :: N.Nat) :: N.Nat where
  Copy n = n

{-@ reflect family Difference @-}
type family Difference a b (n :: N.Nat) :: N.Nat where
  Difference a a n = Copy ((n N.+ 2) N.- n)

-- PLE learns a ~ b after encoding the call. When it unfolds Difference,
-- the argument to Copy must still carry the subtraction law.
{-@ nested :: forall a b n. Proxy a -> Proxy b -> At n -> {u:() | a ~~ b} -> () @-}
nested :: forall (a :: Type) (b :: Type) n. Proxy a -> Proxy b -> At n -> () -> ()
nested _ _ _ _ = two (value (At @(Difference a b n)))

-- Unfolding reveal lets PLE learn n ~ 'S k from the field refinement.
-- It must then revisit Depth n to use the successor equation.
{-@ reflect reveal @-}
reveal :: Bool -> Bool
reveal b = b

data Index (n :: Peano) = Index
data Related a b = Related Bool
{-@ Related :: forall a b. {v:Bool | reveal v => a ~~ b} -> Related a b @-}

later :: forall n k. Related (Index n) (Index ('S k)) -> ()
later (Related b)
  | b         = check (value (At @(Depth k))) (value (At @(Depth n)))
  | otherwise = ()

type instance Lib.Open Maybe = Bool
{-@ reflect family Lib.Closed @-}

importedOpen :: forall (f :: Type -> Type) (a :: Type). Equal (f a) (Maybe Int) -> ()
importedOpen Refl = same @(Lib.Open f) @Bool Proxy Proxy ()

importedClosed :: forall t a. Equal t [a] -> Proxy a -> ()
importedClosed Refl _ = same @(Lib.Closed t) @a Proxy Proxy ()

-- The same equation must work at Nat in naturalAt and Bool in booleanAt.
{-@ reflect family Keep @-}
type family Keep (flag :: Bool) (a :: k) :: k where
  Keep 'True a = a

data Flag (b :: Bool) = Flag

-- Unfolding reveal gives b ~ 'True. PLE must then revisit Keep under the forall.
laterUnderForall :: forall b. Related (Flag b) (Flag 'True) -> ()
laterUnderForall (Related test)
  | test      = same @(forall (a :: Type). Keep b a) @(forall (a :: Type). a) Proxy Proxy ()
  | otherwise = ()

{-@ reflect family Hd @-}
type family Hd (xs :: [k]) :: k where
  Hd (x ': xs) = x

data Bits (xs :: [Bool]) = Bits

-- The family sees an abstract element kind. The match supplies a Bool list.
bit :: forall xs b ys. Equal (Bits xs) (Bits (b ': ys)) -> ()
bit Refl = same @(Flag (Hd xs)) @(Flag b) Proxy Proxy ()

data Types (xs :: [Type]) = Types

-- Here Hd occurs only in the goal, since its result already has kind Type.
firstType :: forall xs a ys. Equal (Types xs) (Types (a ': ys)) -> ()
firstType Refl = same @(Hd xs) @a Proxy Proxy ()

{-@ naturalAt :: forall b n. Equal (Flag b) (Flag 'True) -> At n -> {v:Integer | v == n} @-}
naturalAt :: forall b n. Equal (Flag b) (Flag 'True) -> At n -> Integer
naturalAt Refl _ = value (At @(Keep b n))

booleanAt :: forall b. Equal (Flag b) (Flag 'True) -> ()
booleanAt Refl = same @(Flag (Keep b 'True)) @(Flag 'True) Proxy Proxy ()

-- The application can cast a higher-kinded argument before passing it
-- to a family. Its kind need not be Type.
{-@ compareWhen :: forall a b. Proxy a -> Proxy b -> ok:Bool -> {u:() | ok || a ~~ b} -> () @-}
compareWhen :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> Bool -> () -> ()
compareWhen _ _ _ _ = ()

heterogeneous :: forall f a. Equal (f a) (Maybe Int) -> ()
heterogeneous Refl = compareWhen @(Lib.Open f) @Bool Proxy Proxy True ()

anotherCast :: forall f a. Equal (f a) (Maybe Int) -> ()
anotherCast Refl = compareWhen @(Inspect f) @Bool Proxy Proxy True ()
