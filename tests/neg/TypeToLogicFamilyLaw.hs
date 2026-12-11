{-@ LIQUID "--expect-error-containing=disagrees with the built-in GHC arithmetic law" @-}
{-@ LIQUID "--type-to-logic" @-}
module TypeToLogicFamilyLaw where

import qualified GHC.TypeNats as N

{-@ define family (N.-) n m = n - m @-}
