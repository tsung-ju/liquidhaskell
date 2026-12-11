{-# LANGUAGE DataKinds, GADTs, PolyKinds, TypeFamilies, TypeApplications, ScopedTypeVariables, ImpredicativeTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicFamilyKinds where

import Data.Kind (Type)
import GHC.Exts (RuntimeRep(IntRep), TYPE)
import GHC.TypeLits (Symbol, UnconsSymbol)
import Data.Proxy (Proxy(..))

data Equal a b where Refl :: Equal a a

{-@ agree :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> Equal a b -> () @-}
agree :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> Equal a b -> ()
agree _ _ _ _ = ()

{-@ reflect family Shape @-}
type family Shape (a :: Type) (b :: Type) where
  Shape Int (f (x :: Type)) = Int
  Shape a   b               = Bool

-- Neither argument has a known shape, but the same type cannot be
-- both Int and an application.
shared :: forall (a :: Type) b. Equal a b -> ()
shared Refl = agree @(Shape a b) @Bool Proxy Proxy () Refl

{-@ reflect family Lifted @-}
type family Lifted (t :: Type) where
  Lifted Type = Int
  Lifted t    = Bool

-- Both kinds have head TYPE. Once Refl exposes IntRep, GHC and PLE
-- can distinguish it from the LiftedRep in Type.
differentRep :: forall t. Equal t (TYPE 'IntRep) -> ()
differentRep Refl = agree @(Lifted t) @Bool Proxy Proxy () Refl

-- Returning x fixes its kind to Type. ArgKind binds the kind of x.
{-@ reflect family Argument @-}
type family Argument (t :: Type) :: Type where
  Argument (f x) = x
  Argument y = String

{-@ reflect family ArgKind @-}
type family ArgKind (t :: Type) :: Type where
  ArgKind (f (x :: k)) = k

{-@ reflect family Partial @-}
type family Partial (t :: Type -> Type) :: Type where
  Partial (f x) = x
  Partial y = String

ordinary :: forall t. Equal t (Maybe Bool) -> ()
ordinary Refl = agree @(Argument t) @Bool Proxy Proxy () Refl

-- Only the ordinary arrow matches f x.
arrow :: forall t a. Equal t (a -> Int) -> ()
arrow Refl = agree @(Argument t) @Int Proxy Proxy () Refl

constraintArrow :: forall (a :: Type). Proxy a -> ()
constraintArrow _ = agree @(Argument (Eq a => Int)) @String Proxy Proxy () Refl

differentKind :: forall t. Equal t (Proxy 'True) -> ()
differentKind Refl = agree @(Argument t) @String Proxy Proxy () Refl

captureKind :: forall t. Equal t (Proxy 'True) -> ()
captureKind Refl = agree @(ArgKind t) @Bool Proxy Proxy () Refl

type family Unknown (a :: Type) :: Type -> Type

{-@ reflect family Make @-}
type family Make (b :: Bool) (a :: Type) :: Type where
  Make 'True a = Unknown a Bool

-- Unfolding Make exposes an application. ArgKind can recover the kind
-- of Bool even though the operator Unknown a is stuck.
stuckHead :: forall b (a :: Type). Equal b 'True -> Proxy a -> ()
stuckHead Refl _ = agree @(ArgKind (Make b a)) @Type Proxy Proxy () Refl

-- Both types below have kind Type -> Type. The last argument of
-- (,) Bool is an ordinary argument, whereas Proxy instantiates a forall.
visible :: forall t. Equal t ((,) Bool) -> ()
visible Refl = agree @(Partial t) @Bool Proxy Proxy () Refl

invisible :: forall t. Equal t (Proxy :: Type -> Type) -> ()
invisible Refl = agree @(Partial t) @String Proxy Proxy () Refl

under :: forall (f :: Type -> Type). Equal f Maybe -> ()
under Refl = agree @(forall a. Argument (f a)) @(forall a. a) Proxy Proxy () Refl

promoted :: forall t. Equal t ('Just 'True) -> ()
promoted Refl = agree @(Argument (Proxy t)) @String Proxy Proxy () Refl

variable :: forall (f :: Type -> Type) (a :: Type). Proxy f -> Proxy a -> ()
variable _ _ = agree @(Argument (f a)) @a Proxy Proxy () Refl

-- GHC casts each result of Pick to ResultKind b. Once the branch fixes b,
-- the result should agree with the promoted constructor even under a forall.
{-@ reflect family ResultKind @-}
type family ResultKind (b :: Bool) :: Type where
  ResultKind 'True  = Bool
  ResultKind 'False = Ordering

{-@ reflect family Pick @-}
type Pick :: forall (b :: Bool) -> ResultKind b
type family Pick b where
  Pick 'True  = 'False
  Pick 'False = 'LT

dependent :: forall b. Equal b 'True -> ()
dependent Refl = agree @(Proxy (Pick b)) @(Proxy 'False) Proxy Proxy () Refl

dependentUnderForall :: forall b. Equal b 'False -> ()
dependentUnderForall Refl =
  agree @(forall a. (a, Proxy (Pick b))) @(forall a. (a, Proxy 'LT)) Proxy Proxy () Refl

data Split (p :: Maybe (Char, Symbol))

-- Argument forces the query to record argument kinds. The invisible
-- argument to Nothing is the pair kind (Char, Symbol).
splitEmpty :: forall s. Equal s "" -> ()
splitEmpty Refl = agree @(forall a. (a, Split (UnconsSymbol s)))
                        @(forall a. (a, Split 'Nothing)) Proxy Proxy () Refl

-- Both branches return Type -> Type. Matching the instantiation needs
-- the operator's full kind, including its dependency on k.
type Const :: forall (k :: Type). Type -> Type
data Const x

{-@ reflect family Operator @-}
type family Operator (b :: Bool) :: Type -> Type where
  Operator 'True  = Proxy
  Operator 'False = Const @Type

{-@ reflect family Which @-}
type family Which (f :: Type -> Type) :: Type where
  forall (f :: forall (k :: Type). k -> Type). Which (f @Type) = Int
  Which f = Bool

operator :: forall b. Equal b 'True -> ()
operator Refl = agree @(Which (Operator b)) @Int Proxy Proxy () Refl

operatorUnderForall :: forall b. Equal b 'False -> ()
operatorUnderForall Refl =
  agree @(forall a. (a, Which (Operator b))) @(forall a. (a, Bool)) Proxy Proxy () Refl
