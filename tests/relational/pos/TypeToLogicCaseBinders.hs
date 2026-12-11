{-# LANGUAGE GADTs, ScopedTypeVariables, TypeOperators #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicCaseBinders where

-- Each side projects its own equality. The value casts cancel in Core,
-- leaving just the selector and its case binder on each side.
{-@ relational first ~ second :: { forall a b. x:a -> u:b -> {v:a | a ~~ b}
                                 ~ forall c d. y:c -> w:d -> {v:c | c ~~ d}
                                 | true :=> true :=> true } @-}
first :: forall a b. (a ~ b) => a -> b -> a
first x _ = (x :: b)

second :: forall c d. (c ~ d) => c -> d -> c
second y _ = (y :: d)
