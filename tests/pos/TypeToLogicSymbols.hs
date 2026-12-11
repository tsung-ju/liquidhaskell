{-# LANGUAGE DataKinds, GADTs, ImpredicativeTypes, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--stringtheory" @-}
module TypeToLogicSymbols where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import GHC.TypeLits (ConsSymbol, Symbol, UnconsSymbol)

data Equal a b where Refl :: Equal a a
data Label (s :: Symbol)
data Parts (p :: Maybe (Char, Symbol))
data Letter (c :: Char)

-- GHC checks the final witness. LH must establish equality before receiving it.
{-@ agree :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> Equal a b -> () @-}
agree :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> Equal a b -> ()
agree _ _ _ _ = ()

-- PLE learns the operands after the match. The first character occupies
-- four UTF-8 bytes, and the suffix includes a NUL.
prepend :: forall c s. Equal c '😀' -> Equal s "\0x" -> ()
prepend Refl Refl =
  agree @(forall a. (a, Label (ConsSymbol c s)))
        @(forall a. (a, Label "😀\0x")) Proxy Proxy () Refl

split :: forall s. Equal s "😀\0x" -> ()
split Refl =
  agree @(forall a. (a, Parts (UnconsSymbol s)))
        @(forall a. (a, Parts ('Just '( '😀', "\0x")))) Proxy Proxy () Refl

empty :: forall s. Equal s "" -> ()
empty Refl = agree @(Parts (UnconsSymbol s)) @(Parts 'Nothing) Proxy Proxy () Refl

fromCons :: forall c s. Proxy c -> Proxy s -> Equal (Label (ConsSymbol c s)) (Label "λx") -> ()
fromCons _ _ Refl = agree @(Letter c, Label s) @(Letter 'λ', Label "x") Proxy Proxy () Refl

fromJust :: forall s. Proxy s -> Equal (Parts (UnconsSymbol s)) (Parts ('Just '( 'λ', "x"))) -> ()
fromJust _ Refl = agree @(Label s) @(Label "λx") Proxy Proxy () Refl

fromNothing :: forall s. Proxy s -> Equal (Parts (UnconsSymbol s)) (Parts 'Nothing) -> ()
fromNothing _ Refl = agree @(Label s) @(Label "") Proxy Proxy () Refl

{-@ reflect family First @-}
type family First (xs :: Maybe (Char, Symbol)) where
  First ('Just '(c, s)) = c
  First 'Nothing = '?'

first :: forall s. Equal s "λx" -> ()
first Refl = agree @(Letter (First (UnconsSymbol s))) @(Letter 'λ') Proxy Proxy () Refl
