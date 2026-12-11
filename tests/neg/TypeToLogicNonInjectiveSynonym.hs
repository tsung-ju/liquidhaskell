{-# LANGUAGE GADTs, ScopedTypeVariables #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicNonInjectiveSynonym where

data Equal a b where
  Refl :: Equal a a

type Forget a = Bool

-- Synonyms can discard parameters. Forget Int and Forget Char both expand to Bool.
{-@ forget :: forall a b. Equal (Forget a) (Forget b) -> {v:Bool | a ~~ b} @-}
forget :: forall a b. Equal (Forget a) (Forget b) -> Bool
forget Refl = True
