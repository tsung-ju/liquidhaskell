{-# LANGUAGE DataKinds, GADTs, ImpredicativeTypes, PolyKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--stringtheory" @-}
module TypeToLogicSymbolStuck where

import Data.Kind (Type)
import Data.Proxy (Proxy(..))
import GHC.TypeLits (ConsSymbol, Symbol, UnconsSymbol)

data Equal a b where Refl :: Equal a a
data Label (s :: Symbol) = Label
data Parts (p :: Maybe (Char, Symbol))

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall (a :: Type) (b :: Type). Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ emptySymbol :: forall s. Label s -> {u:() | s == ""} -> () @-}
emptySymbol :: Label s -> () -> ()
emptySymbol _ _ = ()

-- A direct type argument above U+2FFFF has no SMT string literal.
direct :: ()
direct = emptySymbol (Label @"\x30000") ()

-- str.from_code returns the empty string above U+2FFFF. GHC still
-- prepends a character, so the suffix alone is the wrong result.
outside :: forall c. Equal c '\x30000' -> ()
outside Refl = same @(Label (ConsSymbol c "x")) @(Label "x") Proxy Proxy ()

-- A surrogate must not turn into the Unicode replacement character.
surrogate :: forall c. Equal c '\xD800' -> ()
surrogate Refl = same @(Label (ConsSymbol c "x")) @(Label "\xFFFDx") Proxy Proxy ()

-- UnconsSymbol on an unknown symbol can remain stuck.
unknown :: forall (s :: Symbol). Proxy s -> ()
unknown _ = same @(Parts (UnconsSymbol s)) @(Parts 'Nothing) Proxy Proxy ()

wrongTail :: forall s. Equal s "😀x" -> ()
wrongTail Refl = same @(forall a. (a, Parts (UnconsSymbol s)))
                      @(forall a. (a, Parts ('Just '( '😀', "")))) Proxy Proxy ()
