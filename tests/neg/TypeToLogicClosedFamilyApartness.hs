{-# LANGUAGE ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicClosedFamilyApartness where

import Data.Proxy (Proxy(..))

type family Inspect x where
  Inspect Bool = Int
  Inspect x    = Char

{-@ same :: forall a b. Proxy a -> Proxy b -> {v:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- The fallback is blocked until GHC can establish apartness from Bool.
fallback :: forall x. Proxy x -> ()
fallback _ = same @(Inspect x) @Char Proxy Proxy ()
