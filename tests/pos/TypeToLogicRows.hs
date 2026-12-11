{-# LANGUAGE DataKinds, GADTs, ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications, TypeFamilies, TypeOperators #-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicRows where

import Data.Kind (Type)
import GHC.TypeLits (Symbol)

-- The omitted NilRow branch would equate a promoted cons with the empty list.
data Fields (xs :: [(Symbol, Type)]) where
  NilRow :: Fields '[]
  Field  :: a -> Fields xs -> Fields ('(s, a) ': xs)

first :: Fields ('(s, a) ': xs) -> a
first (Field x _) = x

data Uncons (xs :: [Bool]) (b :: Bool) (ys :: [Bool]) where
  U :: Uncons (b ': ys) b ys

-- The same cons determines both indices without evaluating its tail.
{-@ uncons :: forall xs b ys c zs. Uncons xs b ys -> Uncons xs c zs
           -> {v:Bool | b ~~ c && ys ~~ zs} @-}
uncons :: Uncons xs b ys -> Uncons xs c zs -> Bool
uncons U U = True

data Row (xs :: [(Symbol, Type)]) = Row

{-@ different :: forall xs ys. Row xs -> Row ys -> {u:() | xs /= ys} -> () @-}
different :: Row xs -> Row ys -> () -> ()
different _ _ _ = ()

differentLabel :: ()
differentLabel = different (Row @'[ '("x", Int)]) (Row @'[ '("y", Int)]) ()

differentType :: ()
differentType = different (Row @'[ '("x", Int), '("y", Bool)])
                          (Row @'[ '("x", Int), '("y", Char)]) ()

type family Missing :: Type

-- The list constructor remains visible even when a field type is stuck.
nonempty :: ()
nonempty = different (Row @'[ '("x", Missing)]) (Row @'[]) ()

{-@ same :: forall xs ys. Row xs -> Row ys -> {u:() | xs == ys} -> () @-}
same :: Row xs -> Row ys -> () -> ()
same _ _ _ = ()

data SameType a b where
  SameType :: SameType t t

throughBranch :: forall t. SameType t Int -> ()
throughBranch SameType = same (Row @'[ '("x", t)]) (Row @'[ '("x", Int)]) ()
