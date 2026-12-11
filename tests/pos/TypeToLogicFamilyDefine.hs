{-# LANGUAGE DataKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--stringtheory" @-}
module TypeToLogicFamilyDefine where

import GHC.TypeLits (AppendSymbol, Nat, Symbol)
import qualified GHC.TypeNats as N
import qualified TypeToLogicFamilyProvider as Lib

data At (n :: Nat) = At
data TextIndex (s :: Symbol) = TextIndex

-- GHC can reduce Twice n to n + n before LH sees the application.
{-@ define family (N.+) n m = n + m @-}
{-@ define family AppendSymbol x y = concatString x y @-}

{-@ assume value :: forall n. At n -> {v:Integer | v == n} @-}
value :: forall (n :: Nat). At n -> Integer
value _ = 0

{-@ twice :: forall n. At n -> {v:Integer | v == n + n} @-}
twice :: forall (n :: Nat). At n -> Integer
twice _ = value (At @(Lib.Twice n))

-- Step n is stuck for unknown n. Its imported bounds still hold without PLE.
{-@ step :: forall n. At n -> {v:Integer | n <= v && v <= n + 1} @-}
step :: forall n. At n -> Integer
step _ = value (At @(Lib.Step n))

-- The implication says nothing at zero. GHC can still reduce Answer 0.
{-@ define family Answer n = {r | 0 < n => r == 42} @-}
type family Answer (n :: Nat) :: Nat where
  Answer n = 42

{-@ outside :: {v:Integer | v == 42} @-}
outside :: Integer
outside = value (At @(Answer 0))

{-@ checkJoin :: forall r s. TextIndex r -> TextIndex s -> {u:() | strLen r == strLen s + 1} -> () @-}
checkJoin :: forall (r :: Symbol) (s :: Symbol). TextIndex r -> TextIndex s -> () -> ()
checkJoin _ _ _ = ()

joined :: forall (s :: Symbol). TextIndex s -> ()
joined p = checkJoin (TextIndex @(AppendSymbol s "!")) p ()
