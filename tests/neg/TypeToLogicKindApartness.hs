{-# LANGUAGE ConstraintKinds, DataKinds, ScopedTypeVariables, TypeApplications, TypeFamilies #-}
{-@ LIQUID "--type-to-logic" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}
module TypeToLogicKindApartness where

import Data.Kind (Constraint, Type)
import Data.Proxy (Proxy(..))
import GHC.Exts (RuntimeRep(IntRep), TYPE)

{-@ same :: forall a b. Proxy a -> Proxy b -> {u:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

{-@ reflect family Pick @-}
type family Pick (t :: Type) where
  Pick Constraint = Int
  Pick t          = Bool

-- GHC stops at TYPE versus CONSTRAINT, even when the runtime
-- representations would distinguish their arguments.
direct :: ()
direct = same @(Pick (TYPE 'IntRep)) @Bool Proxy Proxy ()

{-@ reflect family Same @-}
type family Same (a :: Type) (b :: Type) where
  Same a a = Int
  Same a b = Bool

repeated :: ()
repeated = same @(Same Type Constraint) @Bool Proxy Proxy ()

{-@ reflect family Both @-}
type family Both (a :: Type) (b :: Type) where
  Both Type Constraint = Int
  Both a    b          = Bool

-- The two occurrences of a must share a substitution. GHC still
-- cannot exclude the first equation.
joint :: forall a. Proxy a -> ()
joint _ = same @(Both a a) @Bool Proxy Proxy ()
