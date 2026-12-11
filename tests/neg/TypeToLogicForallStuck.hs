{-# LANGUAGE DataKinds, GADTs, ImpredicativeTypes, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicForallStuck where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import qualified GHC.TypeNats as N
import GHC.TypeLits (CharToNat, Nat, NatToChar, type (+), type (-))

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- Both Boolean values give Int, but GHC cannot choose an equation for
-- the bound variable. Enumerating native values would prove too much.
{-@ reflect family Ignore @-}
type family Ignore (b :: Bool) where
  Ignore 'True  = Int
  Ignore 'False = Int

stuck :: ()
stuck = same @(forall b. Ignore b) @(forall (b :: Bool). Int) Proxy Proxy ()

data Equal a b where Refl :: Equal a a

{-@ reflect family Keep @-}
type family Keep (f :: Type -> Type) (x :: Type) (y :: Type) where
  Keep Maybe x y = x

-- The match succeeds, but the result refers to the outer binder.
wrongBinder :: forall (f :: Type -> Type). Equal f Maybe -> ()
wrongBinder Refl = same @(forall a b. Keep f a b) @(forall (a :: Type) b. b) Proxy Proxy ()

-- Without evidence for f, the family must remain stuck.
unknown :: forall (f :: Type -> Type). Proxy f -> ()
unknown _ = same @(forall a. Keep f a Int) @(forall a. a) Proxy Proxy ()

data At (n :: Nat)

-- Reducing the sum leaves n bound. It does not force n to be zero.
wrongIdentity :: ()
wrongIdentity = same @(forall n. At (n + (1 - 1))) @(forall (n :: Nat). At 0) Proxy Proxy ()

-- The subtraction has no natural result. Matching its value to a literal
-- would invent a reduction that GHC cannot perform.
underflow :: ()
underflow = same @(forall n. At (n + (0 - 1))) @(forall n. At n) Proxy Proxy ()

{-@ reflect family Same @-}
type family Same (a :: Type) (b :: Type) where
  Same a a = Int
  Same a b = Bool

type family Unknown a :: Type

-- The matching Maybe constructors give no evidence that their arguments
-- are apart. Either argument could still become Int.
openArgument :: forall (t :: Type). Proxy t -> ()
openArgument _ = same @(Same (Maybe t) (Maybe Int)) @Bool Proxy Proxy ()

stuckArgument :: forall (t :: Type). Proxy t -> ()
stuckArgument _ = same @(Same (Maybe (Unknown t)) (Maybe Int)) @Bool Proxy Proxy ()

-- The binder of a is outside the comparison by Same. Instantiating
-- a with Int makes the first equation apply in both examples.
outerIndex :: ()
outerIndex = same @(forall a. Same a Int) @(forall (a :: Type). Bool) Proxy Proxy ()

underAnotherBinder :: ()
underAnotherBinder = same @(forall a. Same (forall (b :: Type). a) (forall (b :: Type). Int))
                          @(forall (a :: Type). Bool) Proxy Proxy ()

-- Both a and b are outside the comparison. They can be instantiated
-- with the same type despite having different indices in the two bodies.
bothOutside :: ()
bothOutside = same @(forall a b. Same (forall (c :: Type). a) (forall (d :: Type). b))
                   @(forall (a :: Type) (b :: Type). Bool) Proxy Proxy ()

-- Unknown might return its argument, so this binder is insufficient.
stuckBody :: ()
stuckBody = same @(Same (forall a. a) (forall a. Unknown a)) @Bool Proxy Proxy ()

-- At f = Maybe and x = Maybe Int, Keep drops a and the two bodies agree.
-- The occurrence of a under the family cannot rule out that substitution.
discarded :: forall (f :: Type -> Type) (x :: Type). Proxy f -> Proxy x -> ()
discarded _ _ = same @(Same (forall (b :: Type). x) (forall a. Maybe (Keep f Int a)))
                     @Bool Proxy Proxy ()

-- At f = Maybe and x = Bool both arguments are Either Int Bool.
-- Equating the two Keep results does not require x to be Char.
ignoredInput :: forall (f :: Type -> Type) (x :: Type). Proxy f -> Proxy x -> ()
ignoredInput _ _ = same @(Same (Either (Keep f Int x) x) (Either (Keep f Int Char) Bool))
                        @Bool Proxy Proxy ()

-- Reflecting Peel gives PLE no equation for Wrap. The branch tells us
-- which function f denotes, but the result of Wrap f a remains opaque.
type family Wrap (f :: Type -> Type) a where
  Wrap Maybe a = Maybe a

{-@ reflect family Peel @-}
type family Peel t where
  Peel (Maybe a) = a

opaque :: forall (f :: Type -> Type) (a :: Type). Equal f Maybe -> Proxy a -> ()
opaque Refl _ = same @(Peel (Wrap f a)) @a Proxy Proxy ()

opaqueUnder :: forall (f :: Type -> Type). Equal f Maybe -> ()
opaqueUnder Refl = same @(forall a. Peel (Wrap f a)) @(forall a. a) Proxy Proxy ()

-- A mismatch inside a forall still needs evidence about the free head.
openBody :: forall (f :: Type -> Type). Proxy f -> ()
openBody _ = same @(Same (forall a. f a) (forall a. [a])) @Bool Proxy Proxy ()

-- SMT division and remainder are total. Neither value specifies GHC's
-- result on a zero divisor, even when PLE learns the divisor later.
divideByZero :: forall n. Equal n 0 -> ()
divideByZero Refl = same @(forall a. (a, At (N.Div 8 n))) @(forall a. (a, At 0)) Proxy Proxy ()

modByZero :: forall n. Equal n 0 -> ()
modByZero Refl = same @(forall a. (a, At (N.Mod 8 n))) @(forall a. (a, At 0)) Proxy Proxy ()

-- The integer logarithm used to invert powers would return zero here.
-- GHC has no equation for this input.
logZero :: forall n. Equal n 0 -> ()
logZero Refl = same @(forall a. (a, At (N.Log2 n))) @(forall a. (a, At 0)) Proxy Proxy ()

data Letter (c :: Char)

-- The first invalid code point must not produce a character that
-- lets Same rule out its first equation.
invalidLetter :: forall n. Equal n 1114112 -> ()
invalidLetter Refl = same @(Same (Letter (NatToChar n)) (Letter 'A')) @Bool Proxy Proxy ()

-- Injectivity alone cannot make CharToNat a left inverse on stuck calls.
outOfRange :: forall n. Equal n 1114112 -> ()
outOfRange Refl = same @(forall a. (a, At (CharToNat (NatToChar n)))) @(forall a. (a, At n)) Proxy Proxy ()

unknownCode :: forall (n :: Nat). Proxy n -> ()
unknownCode _ = same @(At (CharToNat (NatToChar n))) @(At n) Proxy Proxy ()
