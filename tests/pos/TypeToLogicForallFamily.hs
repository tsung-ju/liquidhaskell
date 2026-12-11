{-# LANGUAGE DataKinds, GADTs, ImpredicativeTypes, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilyDependencies, TypeOperators, UndecidableInstances #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
module TypeToLogicForallFamily where

import Data.Kind (Type)
import Data.Proxy
import GHC.TypeLits (AppendSymbol, CharToNat, CmpChar, CmpSymbol, ConsSymbol, Nat, NatToChar, Symbol, UnconsSymbol, type (+), type (-))
import qualified GHC.TypeNats as N

data Equal a b where Refl :: Equal a a

-- GHC checks Refl. LH must prove the equality before seeing that witness.
{-@ agree :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> Equal a b -> () @-}
agree :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> Equal a b -> ()
agree _ _ _ _ = ()

{-@ reflect family Keep @-}
type family Keep (f :: Type -> Type) (x :: Type) (y :: Type) where
  Keep Maybe x y = x

{-@ reflect family Same @-}
type family Same (a :: Type) (b :: Type) where
  Same a a = Int
  Same a b = Bool

-- The match reveals an application. It cannot match a bare Int, whether
-- the Int comes from a pattern or from another occurrence of a variable.
{-@ reflect family Choose @-}
type family Choose a where
  Choose Int = Bool
  Choose a = Char

fallback :: forall t. Equal t (Maybe Int) -> ()
fallback Refl = agree @(Choose t) @Char Proxy Proxy () Refl

repeated :: forall t. Equal t (Maybe Int) -> ()
repeated Refl = agree @(Same t Int, Same Int t) @(Bool, Bool) Proxy Proxy () Refl

-- A qualified type is apart from Maybe a. Two qualified types with
-- the same constraint can still differ in their results.
qualifiedType :: forall t a. Equal t (Maybe a) -> ()
qualifiedType Refl = agree @(Same t (Eq a => Int)) @Bool Proxy Proxy () Refl

qualifiedResult :: forall t. Equal t Int -> ()
qualifiedResult Refl =
  agree @(Same (forall a. Eq a => t) (forall a. Eq a => Bool)) @Bool Proxy Proxy () Refl

-- The only evidence for t is inside the implication. PLE must see
-- it while deciding which equation of Choose applies.
{-@ implies :: forall a b c d. Proxy a -> Proxy b -> Proxy c -> Proxy d
            -> {u:() | a ~~ b => c ~~ d} -> () @-}
implies :: forall (a :: Type) (b :: Type) (c :: Type) (d :: Type). Proxy a -> Proxy b -> Proxy c -> Proxy d -> () -> ()
implies _ _ _ _ _ = ()

conditional :: forall (t :: Type). Proxy t -> ()
conditional _ = implies @t @Int @(Choose t) @Bool Proxy Proxy Proxy Proxy ()

type family Key (a :: k) (b :: Type) = r | r -> a

{-@ reflect family Pack @-}
type family Pack (flag :: Bool) (x :: Type) (a :: Type) where
  Pack 'True x a = Key x a

-- PLE exposes Key x a under the forall. Recovering x must account for
-- the implicit kind argument before x.
unpack :: forall flag (x :: Type) (y :: Type). Equal flag 'True -> Proxy x -> Proxy y -> ()
unpack Refl _ _ = implies @(forall a. Pack flag x a) @(forall a. Key y a) @x @y
                          Proxy Proxy Proxy Proxy ()

-- A repeated variable can fail to match at the head or deep in an argument.
differentHeads :: forall t. Equal t (Maybe Int) -> ()
differentHeads Refl = agree @(Same t [Int]) @Bool Proxy Proxy () Refl

differentFields :: forall t u. Equal t (Maybe (Maybe Int)) -> Equal u (Maybe (Maybe Bool)) -> ()
differentFields Refl Refl = agree @(Same t u) @Bool Proxy Proxy () Refl

-- Matching both occurrences of x in Same x x would require b to be
-- both Int and Bool. Neither field rules out the match on its own.
sharedField :: forall a b. Equal a (Either b b) -> ()
sharedField Refl = agree @(Same a (Either Int Bool)) @Bool Proxy Proxy () Refl

-- A partially applied arrow is still an application. Matching the
-- two domains would require t to be both Int and Bool.
partialArrow :: forall a t. Equal a (Proxy ((->) (t, t))) -> ()
partialArrow Refl = agree @(Same a (Proxy ((->) (Int, Bool)))) @Bool Proxy Proxy () Refl

-- The heads become distinct only after the match reveals f. Compare the
-- bodies under the same binder to exclude the first equation of Same.
differentBodies :: forall (f :: Type -> Type). Equal f Maybe -> ()
differentBodies Refl = agree @(Same (forall a. f a) (forall a. [a])) @Bool Proxy Proxy () Refl

-- The bodies agree. Only the binder kinds distinguish these types.
differentKinds :: forall (t :: Type). Proxy t -> ()
differentKinds _ = implies @t @(forall (a :: Bool). Int) @(Same t (forall (a :: Type). Int)) @Bool
                           Proxy Proxy Proxy Proxy ()

-- GHC can already reduce Same (forall a. a) (forall b. Int). Keeping t
-- abstract until the implication makes PLE compare the two bodies.
boundAndAtom :: forall (t :: Type). Proxy t -> ()
boundAndAtom _ = implies @t @(forall a. a) @(Same t (forall (b :: Type). Int)) @Bool
                         Proxy Proxy Proxy Proxy ()

-- Instantiating x cannot make it refer to the local binder b.
boundAndFree :: forall (t :: Type) (x :: Type). Proxy t -> Proxy x -> ()
boundAndFree _ _ = implies @t @(forall a. a) @(Same t (forall (b :: Type). x)) @Bool
                          Proxy Proxy Proxy Proxy ()

-- The outer a can still be instantiated when Same is reduced. Any
-- replacement comes from outside the forall that binds b.
boundAndOuter :: forall (t :: Type). Proxy t -> ()
boundAndOuter _ = implies @t @(forall b. b)
                         @(forall a. Same t (forall (b :: Type). a))
                         @(forall (a :: Type). Bool) Proxy Proxy Proxy Proxy ()

-- Both binders belong to the compared types. The second binder must
-- not hide the distinction between the two de Bruijn indices.
differentIndices :: forall (t :: Type). Proxy t -> ()
differentIndices _ = implies @t @(forall a (b :: Type). Maybe a)
                            @(Same t (forall (a :: Type) b. Maybe b)) @Bool
                            Proxy Proxy Proxy Proxy ()

boundAndApp :: forall (t :: Type). Proxy t -> ()
boundAndApp _ = implies @t @(forall a. a) @(Same t (forall b. Maybe b)) @Bool
                        Proxy Proxy Proxy Proxy ()

-- Comparing the first fields brings us back to (a,b). The second fields
-- still distinguish the applications and justify the fallback equation.
{-@ cyclicFields :: forall a b x y. Equal a (Either x Int) -> Equal b (Either y Bool)
                 -> {u:() | a ~~ x && b ~~ y} -> () @-}
cyclicFields :: forall a b x y. Equal a (Either x Int) -> Equal b (Either y Bool) -> () -> ()
cyclicFields Refl Refl _ = agree @(Same a b) @Bool Proxy Proxy () Refl

-- The assumptions do not rule out (a,b) = (c,d). We still need to
-- compare (c,d) to find the mismatch between Int and Bool.
possibleRepeat :: forall a b c d x y s t.
                  Equal a (Either c s) -> Equal b (Either d t) ->
                  Equal c (Either x Int) -> Equal d (Either y Bool) -> ()
possibleRepeat Refl Refl Refl Refl = agree @(Same a b) @Bool Proxy Proxy () Refl

-- Same can select its first equation only after Keep returns the outer binder.
outer :: forall (f :: Type -> Type). Equal f Maybe -> ()
outer Refl = agree @(Same (forall a b. Keep f a b) (forall x (y :: Type). x)) @Int Proxy Proxy () Refl

-- A captured argument can itself contain a forall referring to an outer binder.
nested :: forall (f :: Type -> Type). Equal f Maybe -> ()
nested Refl = agree @(forall a. Keep f (forall b. (a,b)) Int) @(forall a b. (a,b)) Proxy Proxy () Refl

{-@ reflect family Wrap @-}
type family Wrap (f :: Type -> Type) a where
  Wrap Maybe a = Maybe a

{-@ reflect family Peel @-}
type family Peel t where
  Peel (Maybe a) = a

-- The application matched by Peel is built by PLE inside the binder.
peel :: forall (f :: Type -> Type). Equal f Maybe -> ()
peel Refl = agree @(forall a. Peel (Wrap f a)) @(forall a. a) Proxy Proxy () Refl

{-@ reflect family Common @-}
type family Common t where
  Common (Either (Maybe a) (Maybe a)) = a

-- PLE builds the first Maybe under the forall. Both occurrences of a
-- must refer to the same binder when Common compares them and returns a.
common :: forall (f :: Type -> Type). Equal f Maybe -> ()
common Refl = agree @(forall a. Common (Either (Wrap f a) (Maybe a))) @(forall a. a) Proxy Proxy () Refl

-- Peel only needs the result of this call. GHC can supply it directly
-- or a GADT can supply it while Opaque itself is still stuck.
type family Opaque (f :: Type -> Type) a where
  Opaque Maybe a = Maybe a

direct :: forall (a :: Type). Proxy a -> ()
direct _ = agree @(Peel (Opaque Maybe a)) @a Proxy Proxy () Refl

given :: forall (f :: Type -> Type) (a :: Type) b.
         Proxy f -> Proxy a -> Equal (Opaque f a) (Maybe b) -> ()
given _ _ Refl = agree @(Peel (Opaque f a)) @b Proxy Proxy () Refl

-- Each equation can fire while the other is undecided. They agree
-- on their overlap, so neither needs to wait for the other.
{-@ reflect family Compatible @-}
type family Compatible (t :: Type) (u :: Type) where
  Compatible t Int = Bool
  Compatible Char u = Bool

first :: forall (t :: Type) u. Proxy t -> Equal u Int -> ()
first _ Refl = agree @(Compatible t u) @Bool Proxy Proxy () Refl

second :: forall t (u :: Type). Equal t Char -> Proxy u -> ()
second Refl _ = agree @(Compatible t u) @Bool Proxy Proxy () Refl

data At (n :: Nat)

{-@ reflect family Offset @-}
type family Offset (f :: Type -> Type) n where
  Offset Maybe n = At (n + 0)

offset :: forall (f :: Type -> Type). Equal f Maybe -> ()
offset Refl = agree @(forall n. Offset f n) @(forall n. At n) Proxy Proxy () Refl

-- PLE learns which equation to use from the match. Only after substituting
-- the argument for n can it finish the addition inside the quantified type.
{-@ reflect family Add @-}
type family Add (f :: Type -> Type) (n :: Nat) where
  Add Maybe n = At (n + (2 + 1))

delayed :: forall (f :: Type -> Type). Equal f Maybe -> ()
delayed Refl = agree @(forall a. (a, Add f 4)) @(forall a. (a, At 7)) Proxy Proxy () Refl

-- The right identity applies without deciding whether the bound n is zero.
rightIdentity :: ()
rightIdentity = agree @(forall n. At (n + (1 - 1))) @(forall n. At n) Proxy Proxy () Refl

unitFactor :: ()
unitFactor = agree @(forall n. At (n N.* ((2 + 1) - 2))) @(forall n. At n) Proxy Proxy () Refl

data Label (s :: Symbol)

emptySuffix :: ()
emptySuffix = agree @(forall s. Label (AppendSymbol s (AppendSymbol "" "")))
                    @(forall s. Label s) Proxy Proxy () Refl

-- Only after PLE selects the equation do the built-ins see 3 and "".
-- Appending to the empty symbol uses GHC's identity rule.
{-@ reflect family Fields @-}
type family Fields (f :: Type -> Type) (n :: Nat) (s :: Symbol) where
  Fields Maybe n s = (At ((n N.* n) - 1), Label (AppendSymbol s "x"))

fields :: forall (f :: Type -> Type). Equal f Maybe -> ()
fields Refl = agree @(forall a. (a, Fields f 3 ""))
                    @(forall a. (a, (At 8, Label "x"))) Proxy Proxy () Refl

-- The base becomes known only after the match. PLE can then evaluate
-- the power inside the binder or recover an exponent from the result.
square :: forall n. Equal n 3 -> ()
square Refl = agree @(forall a. (a, At (n N.^ 2))) @(forall a. (a, At 9)) Proxy Proxy () Refl

exponentOf :: forall n k. Proxy n -> Equal (At (k N.^ n)) (At 8) -> Equal k 2 -> ()
exponentOf _ Refl Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

data Order (o :: Ordering)

-- All three calls are stuck until the branch supplies the divisor.
-- Under the binder, only the PLE equations can revisit them.
division :: forall n. Equal n 3 -> ()
division Refl = agree @(forall a. (a, At (N.Div 8 n), At (N.Mod 8 n), Order (N.CmpNat 8 n)))
                      @(forall a. (a, At 2, At 2, Order 'GT)) Proxy Proxy () Refl

divisionByOne :: forall n. Equal n 1 -> ()
divisionByOne Refl = agree @(forall a. (At (N.Div a n), At (N.Mod a n)))
                           @(forall a. (At a, At 0)) Proxy Proxy () Refl

-- GHC rounds down between consecutive powers of two.
logarithm :: forall n. Equal n 7 -> ()
logarithm Refl = agree @(forall a. (a, At (N.Log2 n))) @(forall a. (a, At 2)) Proxy Proxy () Refl

compareSelf :: forall (n :: Nat) m. Equal n m -> ()
compareSelf Refl = agree @(forall a. (a, Order (N.CmpNat n m))) @(forall a. (a, Order 'EQ)) Proxy Proxy () Refl

compareEqual :: forall n m. Proxy n -> Proxy m -> Equal (Order (N.CmpNat n m)) (Order 'EQ) -> ()
compareEqual _ _ Refl = agree @(At n) @(At m) Proxy Proxy () Refl

data Letter (c :: Char)

-- PLE learns the code point and the character independently. The last
-- valid code point and a surrogate are both Haskell characters.
characters :: forall n c. Equal n 1114111 -> Equal c '\xD800' -> ()
characters Refl Refl =
  agree @(forall a. (a, Letter (NatToChar n), At (CharToNat c), Order (CmpChar c (NatToChar n))))
        @(forall a. (a, Letter '\x10FFFF', At 55296, Order 'LT)) Proxy Proxy () Refl

fromCode :: forall c. Proxy c -> Equal (At (CharToNat c)) (At 65) -> ()
fromCode _ Refl = agree @(Letter c) @(Letter 'A') Proxy Proxy () Refl

fromLetter :: forall n. Proxy n -> Equal (Letter (NatToChar n)) (Letter 'A') -> ()
fromLetter _ Refl = agree @(At n) @(At 65) Proxy Proxy () Refl

sameLetter :: forall c d. Proxy c -> Proxy d -> Equal (Order (CmpChar c d)) (Order 'EQ) -> ()
sameLetter _ _ Refl = agree @(Letter c) @(Letter d) Proxy Proxy () Refl

-- GHC declares NatToChar injective but does not use that declaration to
-- decompose this given equality. Check the implication in LH alone.
sameCode :: forall (n :: Nat) (m :: Nat). Proxy n -> Proxy m -> ()
sameCode _ _ = implies @(Letter (NatToChar n)) @(Letter (NatToChar m)) @(At n) @(At m)
                     Proxy Proxy Proxy Proxy ()

-- Neither direction of the equality rule needs native string order.
compareLabels :: forall (s :: Symbol) t. Equal s t -> ()
compareLabels Refl = agree @(forall a. (a, Order (CmpSymbol s t))) @(forall a. (a, Order 'EQ)) Proxy Proxy () Refl

sameLabel :: forall s t. Proxy s -> Proxy t -> Equal (Order (CmpSymbol s t)) (Order 'EQ) -> ()
sameLabel _ _ Refl = agree @(Label s) @(Label t) Proxy Proxy () Refl

-- U+30000 lies outside the SMT string alphabet. Neither the empty
-- prefix rule nor reflexivity needs to inspect the character.
opaqueLabel :: forall s t. Equal s "" -> Equal t "\x30000" -> ()
opaqueLabel Refl Refl =
  agree @(forall a. (a, Label (AppendSymbol s t), Order (CmpSymbol t "\x30000")))
        @(forall a. (a, Label t, Order 'EQ)) Proxy Proxy () Refl

-- An equality of two applications determines both arguments of
-- ConsSymbol, even when neither application has a literal result.
sameCons :: forall (c :: Char) (s :: Symbol) (d :: Char) (t :: Symbol). Proxy c -> Proxy s -> Proxy d -> Proxy t -> ()
sameCons _ _ _ _ =
  implies @(Label (ConsSymbol c s)) @(Label (ConsSymbol d t))
          @(Letter c, Label s) @(Letter d, Label t) Proxy Proxy Proxy Proxy ()

data Split (p :: Maybe (Char, Symbol))

sameSplit :: forall (s :: Symbol) (t :: Symbol). Proxy s -> Proxy t -> ()
sameSplit _ _ = implies @(Split (UnconsSymbol s)) @(Split (UnconsSymbol t))
                       @(Label s) @(Label t) Proxy Proxy Proxy Proxy ()

-- Splitting the empty symbol requires no native string operations.
splitEmpty :: forall s. Equal s "" -> ()
splitEmpty Refl = agree @(forall a. (a, Split (UnconsSymbol s)))
                        @(forall a. (a, Split 'Nothing)) Proxy Proxy () Refl

-- Congruence uses the same unknown suffix on both sides.
samePrefix :: forall c. Equal c 'a' -> ()
samePrefix Refl = agree @(forall s. Label (ConsSymbol c s))
                        @(forall s. Label (ConsSymbol 'a' s)) Proxy Proxy () Refl
