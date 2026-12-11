{-# LANGUAGE AllowAmbiguousTypes, DataKinds, GADTs, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicCancellation where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import GHC.TypeLits (AppendSymbol, Nat, Symbol)
import qualified GHC.TypeNats as N

data Equal a b where Refl :: Equal a a
data At (n :: Nat) = At
data Label (s :: Symbol) = Label

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ implies :: forall a b x y. Proxy a -> Proxy b -> Proxy x -> Proxy y -> {u:() | a ~~ b => x ~~ y} -> () @-}
implies :: forall (a :: Type) (b :: Type) (x :: Type) (y :: Type). Proxy a -> Proxy b -> Proxy x -> Proxy y -> () -> ()
implies _ _ _ _ _ = ()

-- The shared operand may be a recursive family. In particular, k ~ k + 1
-- must not imply 0 ~ 1 via cancellation or an integer projection.
cycleNat :: forall k. At k -> ()
cycleNat _ = implies @(At (k N.+ 0)) @(At (k N.+ 1)) @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

-- A cycle k ~ k * 2 also satisfies k * 1 ~ k * 2. The left product
-- reduces to k, so we cannot compare the two argument lists.
cycleProduct :: forall k. At k -> ()
cycleProduct _ = implies @(At (k N.* 1)) @(At (k N.* 2)) @(At 1) @(At 2) Proxy Proxy Proxy Proxy ()

cycleSymbol :: forall k. Label k -> ()
cycleSymbol _ = implies @(Label (AppendSymbol k "")) @(Label (AppendSymbol k "a")) @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

cycleDifference :: forall k. At k -> ()
cycleDifference _ = implies @(At (k N.- 0)) @(At (k N.- 1)) @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

cancelOpen :: forall k n m. At k -> At n -> At m -> ()
cancelOpen _ _ _ = implies @(At (k N.+ n)) @(At (m N.+ k)) @(At n) @(At m) Proxy Proxy Proxy Proxy ()

-- If k ~ k + 1, reassociating and commuting the sum gives k + 1 ~ 2 + k.
-- Cancelling the unknown k would then identify 1 with 2.
nonzero :: forall k. At k -> ()
nonzero _ = implies @(At (k N.+ 1)) @(At (2 N.+ k)) @(At 1) @(At 2) Proxy Proxy Proxy Proxy ()

-- With k = n + 2, n ~ n + 1 and the usual offset laws give k - 1 ~ k - 2.
nonzeroDifference :: forall k. At k -> ()
nonzeroDifference _ = implies @(At (k N.- 1)) @(At (k N.- 2)) @(At 1) @(At 2) Proxy Proxy Proxy Proxy ()

-- An imported proof can specialize (n + 1) - 1 ~ n at u = 0 - 1.
-- The two differences then agree, but u + 1 cannot be zero.
type U = 0 N.- 1

underflow :: ()
underflow = implies @(At ((U N.+ 1) N.- 1)) @(At U) @(At (U N.+ 1)) @(At 0) Proxy Proxy Proxy Proxy ()

-- The two premises can both hold with x = 3 and y = 2.
wrongOffset :: forall x y. At x -> At y -> ()
wrongOffset _ _ = implies @(At (x N.+ 1)) @(At (y N.+ 2)) @(At x) @(At y) Proxy Proxy Proxy Proxy ()

-- A product equal to a successor can be periodic. Subtraction on
-- that product need not compute the predecessor of the sum.
openEvenSuccessor :: forall x y. At x -> At y -> ()
openEvenSuccessor _ _ = implies @(At (x N.+ 1)) @(At (y N.* 2)) @(At x) @(At ((y N.* 2) N.- 1)) Proxy Proxy Proxy Proxy ()

wrongPredecessor :: forall x y. At x -> At y -> ()
wrongPredecessor _ _ = implies @(At (x N.+ 1)) @(At (y N.* 2)) @(At x) @(At ((y N.* 2) N.- 2)) Proxy Proxy Proxy Proxy ()

-- With x = 3 and y = 0 the premise holds at z = 2.
wrongRestoredOffset :: forall x y z. Equal (At (x N.- y)) (At 3) -> At z -> ()
wrongRestoredOffset Refl _ = implies @(At x) @(At (z N.+ 1)) @(At z) @(At (y N.+ 1)) Proxy Proxy Proxy Proxy ()

-- A stuck x + 1 need not lose the 1 by subtraction. Multiplication
-- by 1 can return this very same sum, even when x has no numeral.
lateIdentity :: forall x y k. Equal k 1 -> At x -> At y -> ()
lateIdentity Refl _ _ = implies @(At (x N.+ 1)) @(At (y N.* k)) @(At x) @(At ((y N.* k) N.- 1)) Proxy Proxy Proxy Proxy ()

cyclePredecessor :: forall x. At x -> ()
cyclePredecessor _ = implies @(At (x N.+ 1)) @(At x) @(At x) @(At (x N.- 1)) Proxy Proxy Proxy Proxy ()

-- A cyclic k ~ k + k can satisfy both products by distributivity
-- without being the numeral 0.
zeroProduct :: forall k. At k -> ()
zeroProduct _ = implies @(At (k N.* 2)) @(At (k N.* 3)) @(At k) @(At 0) Proxy Proxy Proxy Proxy ()

-- Knowing a projected value still leaves open whether k is a literal.
{-@ projectedEquality :: forall k a b x y. At k -> Proxy a -> Proxy b -> Proxy x -> Proxy y
      -> {v:() | k == 2 && a ~~ b => x ~~ y} -> () @-}
projectedEquality :: forall k (a :: Type) (b :: Type) (x :: Type) (y :: Type).
  At k -> Proxy a -> Proxy b -> Proxy x -> Proxy y -> () -> ()
projectedEquality _ _ _ _ _ _ = ()

cancelProjected :: forall k n m. At k -> At n -> At m -> ()
cancelProjected a _ _ =
  projectedEquality a (Proxy @(At (k N.+ n))) (Proxy @(At (m N.+ k))) (Proxy @(At n)) (Proxy @(At m)) ()

-- A string in a refinement can also be the fallback of a stuck type.
{-@ atLabel :: forall s a b. Label s -> Proxy a -> Proxy b
      -> {v:() | s == "x" => a ~~ b} -> () @-}
atLabel :: forall (s :: Symbol) (a :: Type) (b :: Type). Label s -> Proxy a -> Proxy b -> () -> ()
atLabel _ _ _ _ = ()

type family Name a :: Symbol

projectedSymbol :: forall (a :: Type). Proxy a -> ()
projectedSymbol _ = atLabel @(Name a) @(Label (Name a)) @(Label "x") Label Proxy Proxy ()

-- AppendSymbol can compute a literal outside the SMT alphabet.
-- With s = "\x30000\&a" the premise holds.
opaqueAppend :: forall s. Label s -> ()
opaqueAppend _ = implies @(Label (AppendSymbol s "b")) @(Label "\x30000\&ab") @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

-- When n ~ n + 2, distribution can identify 2*n with 2*(n+1)
-- and 4^n with 4^(n+1). A finite multiplier or base alone cannot
-- distinguish the unknown inputs. Squaring can lose a period of four.
periodicProduct :: forall n. At n -> ()
periodicProduct _ = implies @(At (2 N.* n)) @(At (2 N.* (n N.+ 1))) @(At n) @(At (n N.+ 1)) Proxy Proxy Proxy Proxy ()

periodicExponent :: forall n. At n -> ()
periodicExponent _ = implies @(At (4 N.^ n)) @(At (4 N.^ (n N.+ 1))) @(At n) @(At (n N.+ 1)) Proxy Proxy Proxy Proxy ()

periodicSquare :: forall n. At n -> ()
periodicSquare _ = implies @(At (n N.^ 2)) @(At ((n N.+ 2) N.^ 2)) @(At n) @(At (n N.+ 2)) Proxy Proxy Proxy Proxy ()

-- With an infinite run of a's, a and aa can have the same extension.
prefix :: forall s. Label s -> ()
prefix _ = implies @(Label (AppendSymbol s "a")) @(Label (AppendSymbol s "aa")) @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

suffix :: forall s. Label s -> ()
suffix _ = implies @(Label (AppendSymbol "a" s)) @(Label (AppendSymbol "aa" s)) @(At 0) @(At 1) Proxy Proxy Proxy Proxy ()

-- The common factor could be zero.
unknownFactor :: forall n m k. Equal (n N.* k) (m N.* k) -> ()
unknownFactor Refl = same @(At n) @(At m) Proxy Proxy ()

-- Even a known factor must be nonzero. The match supplies the literal
-- after we have encoded the two products.
zeroFactor :: forall n m k. Equal (k N.* n) (k N.* m) -> Equal k 0 -> ()
zeroFactor Refl Refl = same @(At n) @(At m) Proxy Proxy ()

{-@ atThree :: forall n a b. At n -> Proxy a -> Proxy b -> {u:() | n == 3 => a ~~ b} -> () @-}
atThree :: forall (n :: Nat) (a :: Type) (b :: Type). At n -> Proxy a -> Proxy b -> () -> ()
atThree _ _ _ _ = ()

-- A stuck type can project to 3. Even if its product with zero reduces
-- to a literal, the type itself need not be the literal 3.
erased :: forall n k. Equal (k N.* n) 0 -> Equal k 0 -> ()
erased Refl Refl = atThree @n @(At n) @(At 3) At Proxy Proxy ()

-- Knowing the value of the sum does not imply that it reduced to 5.
projected :: forall (n :: Nat). Proxy n -> ()
projected _ = atThree @n @(At (n N.+ 2)) @(At 5) At Proxy Proxy ()

-- 4 - 3 and 5 - 4 agree, but 3 and 5 differ.
oppositeSides :: forall n m k. Equal (k N.- n) (m N.- k) -> ()
oppositeSides Refl = same @(At n) @(At m) Proxy Proxy ()

-- "a" ++ "ba" and "ab" ++ "a" agree, but "ba" and "ab" differ.
prefixSuffix :: forall s t u. Equal (AppendSymbol u s) (AppendSymbol t u) -> ()
prefixSuffix Refl = same @(Label s) @(Label t) Proxy Proxy ()

-- Only the Known branch has evidence for n ~ 3.
data Choice n where
  Known :: Equal (n N.+ 2) 5 -> Choice n
  Unknown :: Choice n

sibling :: forall n. Choice n -> ()
sibling (Known Refl) = same @(At n) @(At 3) Proxy Proxy ()
sibling Unknown = same @(At n) @(At 3) Proxy Proxy ()

-- These two matches would give n ~ 3 if they occurred in the same branch.
data Alternative n t where
  Sum :: Equal (At (n N.+ 2)) t -> Alternative n t
  Five :: Equal t (At 5) -> Alternative n t

separate :: forall n t. Alternative n t -> ()
separate (Sum Refl) = same @(At n) @(At 3) Proxy Proxy ()
separate (Five Refl) = same @(At n) @(At 3) Proxy Proxy ()

-- A saturated family need not be injective. The two applications of
-- Ignore can agree even when n + 2 differs from 5.
type family Ignore (n :: Nat) :: Type

nonInjective :: forall n. Equal (Ignore (n N.+ 2)) (Ignore 5) -> ()
nonInjective Refl = same @(At n) @(At 3) Proxy Proxy ()
