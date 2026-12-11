{-# LANGUAGE ImpredicativeTypes, RequiredTypeArguments, TypeApplications #-}

{-@ LIQUID "--expect-error-containing=Liquid Type Mismatch" @-}

{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicForallVisibility where
import Data.Proxy (Proxy(..))

{-@ same :: forall a b. Proxy a -> Proxy b -> {v:() | a ~~ b} -> () @-}
same :: forall a b. Proxy a -> Proxy b -> () -> ()
same _ _ _ = ()

-- Required and invisible quantification are distinct at nominal role.
bad :: ()
bad = same @(forall a. a -> a) @(forall a -> a -> a) Proxy Proxy ()
