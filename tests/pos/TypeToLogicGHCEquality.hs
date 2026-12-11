{-# LANGUAGE AllowAmbiguousTypes   #-}
{-# LANGUAGE DataKinds             #-}
{-# LANGUAGE GADTs                 #-}
{-# LANGUAGE ImpredicativeTypes    #-}
{-# LANGUAGE LinearTypes           #-}
{-# LANGUAGE PolyKinds             #-}
{-# LANGUAGE RequiredTypeArguments #-}
{-# LANGUAGE ScopedTypeVariables   #-}
{-# LANGUAGE TypeApplications      #-}
{-# LANGUAGE TypeFamilies          #-}
{-# LANGUAGE TypeOperators         #-}

{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--stringtheory" @-}
module TypeToLogicGHCEquality where

import Data.Kind (Constraint, Type)
import Data.Proxy (Proxy(..))
import Data.Type.Equality ((:~~:)(HRefl))
import GHC.TypeLits (Nat, Symbol, AppendSymbol, CmpSymbol, type (+))
import qualified GHC.TypeNats as N

data Equal a b where
  Refl :: Equal a a

-- GHC checks Refl at the call site. The refinement obligation is on the
-- preceding unit argument, before the equality witness enters scope.
{-@ agree :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> Equal a b -> () @-}
agree :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> Equal a b -> ()
agree _ _ _ _ = ()

data At (n :: Nat) = At
data Label (s :: Symbol) = Label

type family Pick a where
  Pick [a] = Maybe a
  Pick a   = Bool

normalized :: forall (a :: Type). Proxy a -> ()
normalized _ = agree @(Pick [a]) @(Maybe a) Proxy Proxy () Refl

arithmetic :: ()
arithmetic = agree @(At (1 + 2)) @(At 3) Proxy Proxy () Refl

-- GHC folds the inner call first. The outer call must use that result
-- even when no other occurrence of the simplified application is in scope.
nested :: ()
nested = agree @(At (1 + (1 + 1))) @(At 3) Proxy Proxy () Refl

productIndex :: ()
productIndex = agree @(At ((2 + 3) N.* (4 N.- 1))) @(At 15) Proxy Proxy () Refl

data Row (xs :: [(Symbol, Nat)])

row :: ()
row = agree @(Row '[ '(AppendSymbol "α" (AppendSymbol "b" "c"), 1 + (1 + 1))])
            @(Row '[ '("αbc", 3)]) Proxy Proxy () Refl

symbols :: ()
symbols = agree @(Label (AppendSymbol "a" "b")) @(Label "ab") Proxy Proxy () Refl

-- Here GHC uses a given equality backwards. The step from n - 2 ~ 3
-- to n ~ 5 goes through 3 + 2 ~ n.
solveDifference :: forall n. Equal 3 (n N.- 2) -> ()
solveDifference Refl = agree @(At n) @(At 5) Proxy Proxy () Refl

solveSum :: forall n. Equal (n + 2) 5 -> ()
solveSum Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

solveSuffix :: forall s. Equal (AppendSymbol "abc" s) "abcd" -> ()
solveSuffix Refl = agree @(Label s) @(Label "d") Proxy Proxy () Refl

data Order (o :: Ordering)

-- GHC stores NUL as two bytes in a FastString. Lexical comparison
-- still orders it before an ASCII letter, just as the solver must.
compareNul :: forall s. Equal s "\0" -> ()
compareNul Refl = agree @(Order (CmpSymbol s "a")) @(Order 'LT) Proxy Proxy () Refl

-- Projecting both At arguments exposes n + 2 ~ 5.
wrappedSum :: forall n. Equal (At (n + 2)) (At 5) -> ()
wrappedSum Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

-- The two matches must be combined before projecting the arguments.
throughType :: forall n t. Equal (At (n + 2)) t -> Equal t (At 5) -> ()
throughType Refl Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

-- Here the intermediate equality is inside the constructor.
throughIndex :: forall n j. Equal j 5 -> Equal (At (n + 2)) (At j) -> ()
throughIndex Refl Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

-- The other match can also supply an operand.
knownOperand :: forall n j. Equal (At (n + j)) (At 5) -> Equal j 2 -> ()
knownOperand Refl Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

-- GHC first infers j ~ 2 from the second match. Substituting this
-- result in the first match gives n + 3 ~ 6.
derivedOperand :: forall n j. Equal (At (n + (j + 1))) (At 6) -> Equal (At (j + 2)) (At 4) -> ()
derivedOperand Refl Refl = agree @(At n) @(At 3) Proxy Proxy () Refl

-- The equality n + 2 ~ 5 is available only inside the refinement.
-- There is no GHC coercion for LH to inspect.
{-@ implies :: forall a b x y. Proxy a -> Proxy b -> Proxy x -> Proxy y -> {u:() | a ~~ b => x ~~ y} -> () @-}
implies :: forall a b x y. Proxy a -> Proxy b -> Proxy x -> Proxy y -> () -> ()
implies _ _ _ _ _ = ()

lateSum :: forall n. At n -> ()
lateSum _ = implies @(At (n + 2)) @(At 5) @(At n) @(At 3) Proxy Proxy Proxy Proxy ()

-- Neither family reduces. Only the premise of the refinement tells LH
-- which literals their applications denote.
type family Size a :: Nat
type family Name a :: Symbol

{-@ readIndices :: forall a b n s. Proxy a -> Proxy b -> At n -> Label s
      -> {u:() | a ~~ b => n == 3 && s == "x"} -> () @-}
readIndices :: forall (a :: Type) (b :: Type) n s. Proxy a -> Proxy b -> At n -> Label s -> () -> ()
readIndices _ _ _ _ _ = ()

lateIndices :: forall (a :: Type). Proxy a -> ()
lateIndices _ = readIndices @(At (Size a), Label (Name a)) @(At 3, Label "x")
                            @(Size a) @(Name a) Proxy Proxy At Label ()

-- The first two matches equate the sums. The third supplies the literal
-- needed to cancel k even if one of the other operands is zero.
cancelSum :: forall n m k j. Equal (k + n) j -> Equal j (m + k) -> Equal k 2 -> ()
cancelSum Refl Refl Refl = agree @(At n) @(At m) Proxy Proxy () Refl

-- A numeral on one side lets us recover both operands without
-- assuming that equality of two stuck calls identifies their inputs.
offsets :: forall x y. Equal (At (x + 1)) (At 8) -> At y -> ()
offsets Refl _ = implies @(At (x + 1)) @(At (y + 2)) @(At x) @(At (y + 1)) Proxy Proxy Proxy Proxy ()

evenSuccessor :: forall x y. Equal (At (x + 1)) (At 8) -> At y -> ()
evenSuccessor Refl _ = implies @(At (x + 1)) @(At (y N.* 2)) @(At x) @(At ((y N.* 2) N.- 1)) Proxy Proxy Proxy Proxy ()

-- The premise alone determines a common predecessor. In particular
-- there is no given for GHC to solve or literal result to invert.
openOffsets :: forall x y. At x -> At y -> ()
openOffsets _ _ = implies @(At (x + 1)) @(At (y + 2)) @(At x) @(At (y + 1)) Proxy Proxy Proxy Proxy ()

-- Either position can supply the known operand, even after encoding.
lateOffset :: forall x y k. At x -> At y -> Equal k 7 -> ()
lateOffset _ _ Refl = implies @(At (1 + x)) @(At (k + y)) @(At x) @(At (y + 6)) Proxy Proxy Proxy Proxy ()

lateMultiple :: forall x y k. At x -> At y -> Equal k 3 -> Equal (k N.* y) 12 -> ()
lateMultiple _ _ Refl Refl = implies @(At (1 + x)) @(At (k N.* y)) @(At x) @(At ((k N.* y) N.- 1)) Proxy Proxy Proxy Proxy ()

zeroProduct :: forall k. Equal (At (k N.* 2)) (At 0) -> ()
zeroProduct Refl = agree @(At k) @(At 0) Proxy Proxy () Refl

-- A literal result forces both inputs to a sum to be literals.
-- This excludes the empty case without assuming a value for n.
data Sized (n :: Nat) a where
  Empty :: Sized 0 a
  More :: a -> Sized n a -> Sized (n + 1) a

clashHead :: Sized (n + 1) a -> a
clashHead (More x _) = x

-- A finite product with a nonzero factor forces the other factor
-- to be finite too. The common value need not appear in both givens.
cancelProduct :: forall n m. Equal (At (n N.* 2)) (At (m N.* 2)) -> Equal (At (n N.* 2)) (At 12) -> ()
cancelProduct Refl Refl = agree @(At n) @(At m) Proxy Proxy () Refl

-- The last match supplies the shared factor after both products.
lateFactor :: forall n m k. Equal (k N.* n) (k N.* m) -> Equal n 3 -> Equal k 2 -> ()
lateFactor Refl Refl Refl = agree @(At n) @(At m) Proxy Proxy () Refl

-- A known difference recovers both minuends as 3 + k.
cancelDifference :: forall n m k. Equal (At (n N.- k)) (At 3) -> At m -> ()
cancelDifference Refl _ = implies @(At (m N.- k)) @(At 3) @(At n) @(At m) Proxy Proxy Proxy Proxy ()

-- Even if both subtractions are stuck, distinct finite minuends
-- cannot give the same difference at a shared subtrahend.
finiteMinuends :: forall k. At k -> ()
finiteMinuends _ = implies @(At (3 N.- k)) @(At (4 N.- k)) @(At 3) @(At 4) Proxy Proxy Proxy Proxy ()

cancelMinuend :: forall n m k. Equal (At (k N.- n)) (At (k N.- m)) -> Equal k 7 -> ()
cancelMinuend Refl Refl = agree @(At n) @(At m) Proxy Proxy () Refl

-- The known number can instead be the difference. Neither operand
-- needs to be a literal, and the premise can arrive in a refinement.
restoreDifference :: forall x y. At x -> At y -> ()
restoreDifference _ _ = implies @(At (x N.- y)) @(At 3) @(At x) @(At (3 + y)) Proxy Proxy Proxy Proxy ()

zeroDifference :: forall x y. At x -> At y -> ()
zeroDifference _ _ = implies @(At (x N.- y)) @(At 0) @(At x) @(At y) Proxy Proxy Proxy Proxy ()

equalDifferences :: forall x y z. Equal (At (x N.- y)) (At 3) -> At z -> ()
equalDifferences Refl _ = implies @(At (x N.- z)) @(At 3) @(At y) @(At z) Proxy Proxy Proxy Proxy ()

-- A shared literal can come from a difference on one side and a sum
-- in the opposite order on the other.
sumAndDifference :: forall x y z. Equal (At x) (At (y + 3)) -> At z -> ()
sumAndDifference Refl _ = implies @(At (x N.- z)) @(At 3) @(At y) @(At z) Proxy Proxy Proxy Proxy ()

-- The sum 3 + y is implicit in the given difference. Its predecessor
-- must agree with the one exposed by the refinement.
restoredOffset :: forall x y z. Equal (At (x N.- y)) (At 3) -> At z -> ()
restoredOffset Refl _ = implies @(At x) @(At (z + 1)) @(At z) @(At (y + 2)) Proxy Proxy Proxy Proxy ()

cancelSuffix :: forall s t. Equal (Label (AppendSymbol s "x")) (Label (AppendSymbol t "x")) -> ()
cancelSuffix Refl = agree @(Label s) @(Label t) Proxy Proxy () Refl

visible :: ()
visible = agree @(forall a -> a %1 -> a) @(forall b -> b %1 -> b) Proxy Proxy () Refl

dependent :: ()
dependent = agree @(forall k (a :: k). Proxy a) @(forall l (b :: l). Proxy b) Proxy Proxy () Refl

-- The free variables in the two bodies agree by separate GADT matches.
captures :: forall (a :: Type) (b :: Type) c d. Equal a c -> Equal b d -> ()
captures Refl Refl = agree @(forall p. (a, p) -> b) @(forall q. (c, q) -> d) Proxy Proxy () Refl

-- Substituting a compound type for a free variable can change the shape
-- of the quantified body. Repeated occurrences must still denote one type.
compound :: forall (x :: Type) y. Equal x (Maybe y) -> ()
compound Refl = agree @(forall p. (x, p, x)) @(forall q. (Maybe y, q, Maybe y)) Proxy Proxy () Refl

binderKind :: forall (k :: Type). Equal k Type -> ()
binderKind Refl = agree @(forall (p :: k). Proxy p) @(forall (q :: Type). Proxy q) Proxy Proxy () Refl

-- The first argument of Pick mentions the outer binder under another forall.
underBinders :: ()
underBinders = agree @(forall a b. (Pick [a], b)) @(forall c d. (Maybe c, d)) Proxy Proxy () Refl

underNat :: ()
underNat = agree @(forall n. At (n + 0)) @(forall m. At m) Proxy Proxy () Refl

{-@ atKind :: forall k a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
atKind :: forall k (a :: k) (b :: k). Proxy a -> Proxy b -> () -> ()
atKind _ _ _ = ()

atNat :: ()
atNat = atKind @Nat @(1 + 2) @3 Proxy Proxy ()

atConstructor :: ()
atConstructor = atKind @(Type -> Type) @Maybe @Maybe Proxy Proxy ()

{-@ acrossKinds :: forall k l a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
acrossKinds :: forall k l (a :: k) (b :: l). Proxy a -> Proxy b -> () -> ()
acrossKinds _ _ _ = ()

-- HRefl gives both k ~ l and a ~~ b. The latter is needed here even
-- though the declared kinds of a and b are distinct variables.
transport :: forall k l (a :: k) (b :: l). (a :~~: b) -> ()
transport HRefl = acrossKinds @k @l @a @b Proxy Proxy ()

{-@ different :: forall k f g. Proxy f -> Proxy g -> {u:() | f /= g} -> () @-}
different :: forall k (f :: k) (g :: k). Proxy f -> Proxy g -> () -> ()
different _ _ _ = ()

-- GHC keeps Type and Constraint distinct even though their comparison
-- can block a closed type family from choosing its fallback equation.
distinctKinds :: ()
distinctKinds = different @Type @Type @Constraint Proxy Proxy ()

-- Both sides take Type and yield a constructor of kind Type -> Type.
-- Proxy instantiates a forall, while g takes an ordinary argument.
ordinary :: forall (g :: Type -> Type -> Type). Proxy g -> ()
ordinary _ = different @(Type -> Type) @Proxy @(g Type) Proxy Proxy ()

-- Now both instantiate a forall. Only Proxy's domain depends on k.
polymorphic :: forall (g :: forall k. Type -> Type). Proxy (g @Type) -> ()
polymorphic _ = different @(Type -> Type) @Proxy @(g @Type) Proxy Proxy ()

{-@ sixChars :: forall s. Label s -> {u:() | strLen s == 6} -> () @-}
sixChars :: forall s. Label s -> () -> ()
sixChars _ _ = ()

escapedSymbol :: ()
escapedSymbol = sixChars (Label @"\\u{61}") ()
