{-# LANGUAGE TypeApplications, TypeFamilies #-}

{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicNullaryFamily where

import Data.Proxy (Proxy(..))

type family Default where
  Default = Int

{-@ different :: forall a b. Proxy a -> Proxy b -> {v:() | a /= b} -> () @-}
different :: Proxy a -> Proxy b -> () -> ()
different _ _ _ = ()

-- A family name does not give its result a distinct nominal identity.
bad :: ()
bad = different @Default @Int Proxy Proxy ()
