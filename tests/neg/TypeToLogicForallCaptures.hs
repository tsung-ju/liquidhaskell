{-# LANGUAGE ImpredicativeTypes, ScopedTypeVariables, TypeApplications #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicForallCaptures where

import Data.Proxy (Proxy(..))

{-@ same :: forall a b. Proxy a -> Proxy b -> {v:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- Renaming the bound argument is harmless. The free result type is significant.
captures :: forall x y. Proxy x -> Proxy y -> ()
captures _ _ = same @(forall a. a -> x) @(forall b. b -> y) Proxy Proxy ()

{-@ different :: forall a b. Proxy a -> Proxy b -> {v:() | a /= b} -> () @-}
different :: forall a b. Proxy a -> Proxy b -> () -> ()
different _ _ _ = ()

-- x can be instantiated with forall b. b -> b. The b in that type is
-- bound locally and does not refer to the surrounding a.
closed :: forall x. Proxy x -> ()
closed _ = different @(forall a. a -> x) @(forall a. a -> (forall b. b -> b)) Proxy Proxy ()
