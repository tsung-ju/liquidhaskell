{-# LANGUAGE OverloadedStrings #-}

-- | Built-in family laws, their Fixpoint equations and their use in
-- nominal evidence. GHC.Builtin.Types.Literals supplies two kinds of
-- rules. sfMatchFam reduces a call and sfInteract deduces an equality
-- from another equality between types.
module Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Builtin
  ( builtinFamilyLaw, builtinFacts, builtinResult
  , reduceBuiltin, builtinEquations ) where

import Data.Char (ord)
import Data.Maybe (mapMaybe)
import qualified Data.HashMap.Strict as M
import qualified GHC.Builtin.Types as G
import qualified GHC.Builtin.Types.Literals as G
import qualified GHC.Core.Coercion.Axiom as G
import qualified GHC.Core.TyCo.Rep as G
import qualified GHC.Core.TyCon as G
import qualified GHC.Core.Type as G
import GHC.Data.Pair (Pair(..))
import GHC.Types.Basic (Boxity(..))
import qualified Liquid.GHC.API as G

import qualified Language.Fixpoint.Types as F
import Language.Haskell.Liquid.Transforms.TypeToLogic.Representation
  ( encodeLiteral, applyFamily, tyCon, typeSort, number, typeSymbol, tyConSymbol
  , appTy, appTyFun, appTyArg, numTyLit, charTyLit, strTyLit, isNumTyLit, isStrTyLit
  , observeNum, observeChar, observeStr, ExprWriter, restrict, runAndWriter, execAndWriter )
import qualified Language.Haskell.Liquid.Transforms.TypeToLogic.Representation as Representation (cancelLeft, cancelRight)
import Language.Haskell.Liquid.Transforms.TypeToLogic.Family.Match
  ( FamilyEquation(..), apartEquations, atom, capture, matchPatterns, matches, selectEquation )
import Language.Haskell.Liquid.Types.Specs (FamilyDirective(..))
import Language.Haskell.Liquid.Types.Types (BodyV(..))

applySymbol :: F.Symbol -> [F.Expr] -> F.Expr
applySymbol = F.eApps . F.EVar

-- Subtraction constrains the result only on inputs where it cannot underflow.
builtinFamilyLaw :: G.TyCon -> Maybe FamilyDirective
builtinFamilyLaw tc
  | tc == G.typeNatSubTyCon = Just (DefineFamily ["x", "y"] (R "v" law))
  | tc == G.typeNatAddTyCon = Just (binary F.Plus)
  | tc == G.typeNatMulTyCon = Just (binary F.Times)
  | otherwise = Nothing
  where
    binary op = DefineFamily ["x", "y"] (E (F.EBin op x y))
    x = F.EVar "x"
    y = F.EVar "y"
    law = F.PImp (F.PAtom F.Le y x) (F.EEq (F.EVar "v") (F.EBin F.Minus x y))

-- GHC's symbolic rewrites and its literal evaluator have different
-- interfaces. Instantiating a rewrite with reflexive coercions on fresh
-- variables recovers the equation, e.g. Add0R gives x + 0 ~ x. Literal
-- folding needs actual literals and supplies no symbolic equation.
symbolicEquations :: G.TyCon -> [FamilyEquation]
symbolicEquations tc = maybe [] (mapMaybe recover . G.sfMatchFam) (G.isBuiltInSynFamTyCon_maybe tc)
  where
    vars = map G.mkTyVarTy (G.tyConTyVars tc)
    recover rule = do
      let args = take (G.bifrw_arity rule) vars
      Pair lhs rhs <- G.bifrw_proves rule [Pair x x | x <- args]
      (headTc, pats) <- G.splitTyConApp_maybe lhs
      (_, result) <- G.bifrw_match rule pats
      if headTc == tc && G.eqType result rhs
        then Just (FamilyEquation pats rhs [])
        else Nothing

-- Match the type arguments themselves. A native projection equal to zero
-- does not establish that the argument is the literal 0 required by Add0R.
builtinReductions :: [FamilyEquation] -> [F.Expr] -> [(F.Expr, F.Expr)]
builtinReductions rules xs = mapMaybe symbolic rules
  where
    symbolic eq = either (const Nothing) Just $ do
      (bs, conditions) <- matchPatterns (const Nothing) xs (equationLhs eq)
      rhs <- case equationRhs eq of
        G.TyVarTy a -> capture bs a
        t -> atom t
      pure (rhs, matches conditions)

type UnaryRule = F.Expr -> ExprWriter F.Expr

-- A unary rule can supply a reverse literal rule if the family is
-- injective on all inputs. A binary rule also carries GHC's rewrites.
data Builtin
  = Unary UnaryRule (Maybe UnaryRule)
  | Binary [FamilyEquation] (F.Expr -> F.Expr -> ExprWriter F.Expr)
  | ConsSymbol
  | UnconsSymbol

builtins :: M.HashMap G.TyCon Builtin
builtins = M.fromList
  [ arithmetic G.typeNatAddTyCon F.Plus id
  , arithmetic G.typeNatMulTyCon F.Times id
  , arithmetic G.typeNatSubTyCon F.Minus (restrict (\(x,y) -> F.PAtom F.Le y x))
  , arithmetic G.typeNatDivTyCon F.Div positiveDivisor
  , arithmetic G.typeNatModTyCon F.Mod positiveDivisor
  , (G.typeNatLogTyCon, Unary log2Literal Nothing)
  , (G.typeNatToCharTyCon, Unary toChar (Just toNat))
  , (G.typeCharToNatTyCon, Unary toNat (Just toChar))
  , builtin G.typeCharCmpTyCon observeChar (fmap (ordering (F.PAtom F.Lt)))
  , builtin G.typeNatCmpTyCon observeNum (fmap (ordering (F.PAtom F.Lt)))
  , builtin G.typeNatExpTyCon observeNum (binary numTyLit powerName)
  -- String operations are uninterpreted with string theory off.
  , (G.typeConsSymbolTyCon, ConsSymbol)
  , (G.typeUnconsSymbolTyCon, UnconsSymbol)
  , builtin G.typeSymbolCmpTyCon observeStr (fmap (ordering stringLt))
  , builtin G.typeSymbolAppendTyCon observeStr (binary strTyLit "concatString")
  ]
  where
    builtin tc observe compute = (tc, Binary (symbolicEquations tc) foldInputs)
      where foldInputs x y = compute (liftA2 (,) (observe x) (observe y))
    arithmetic tc op guard = builtin tc observeNum (fmap (numTyLit . uncurry (F.EBin op)) . guard)
    positiveDivisor = restrict (F.PAtom F.Lt (number 0) . snd)
    binary mkLiteral name = fmap (\(x,y) -> mkLiteral (applySymbol name [x,y]))
    -- GHC's LogDef leaves Log2 0 stuck.
    log2Literal x = integerLog (number 2) <$> restrict (F.PAtom F.Lt (number 0)) (observeNum x)
    -- GHC accepts every code point through maxBound, including surrogates.
    -- Outside this range NatToChar stays stuck.
    toChar x = charTyLit <$> restrict inRange (observeNum x)
    toNat x = numTyLit <$> restrict inRange (observeChar x)
    inRange n = F.pAnd [F.PAtom F.Le (number 0) n, F.PAtom F.Le n maxChar]
    maxChar = number (toInteger (ord (maxBound :: Char)))
    stringLt x y = applySymbol "strLt" [x,y]
    ordering lt (x,y) = F.EIte (lt x y) (tyCon G.promotedLTDataCon) $
                        F.EIte (F.EEq x y) (tyCon G.promotedEQDataCon) (tyCon G.promotedGTDataCon)

-- A surrogate or a character above U+2FFFF makes the entire symbol
-- opaque. In particular, str.from_code outside its range returns "".
consSymbol :: F.Expr -> F.Expr -> ExprWriter F.Expr
consSymbol c s = liftA2 prepend (restrict fits (observeChar c)) (observeStr s)
  where
    prepend i t = strTyLit (applySymbol "concatString" [applySymbol "strFromCode" [i], t])
    fits i = F.pAnd [ F.PAtom F.Le (number 0) i, F.PAtom F.Le i (number 0x2ffff)
                    , F.pOr [F.PAtom F.Lt i (number 0xd800), F.PAtom F.Lt (number 0xdfff) i] ]

-- GHC.Builtin.Types.Literals.computeUncons returns a promoted Maybe
-- whose element kind is (Char, Symbol).
unconsResult :: Maybe (F.Expr, F.Expr) -> F.Expr
unconsResult fields = case fields of
  Nothing -> appTy (tyCon G.promotedNothingDataCon) pairKind
  Just (c, s) -> appTy (appTy (tyCon G.promotedJustDataCon) pairKind)
                       (appTy (appTy pair c) s)
  where
    char = tyCon G.charTyCon
    symbol = tyCon G.typeSymbolKindCon
    pair = appTy (appTy (tyCon (G.promotedTupleDataCon Boxed 2)) char) symbol
    pairKind = appTy (appTy (tyCon G.pairTyCon) char) symbol

emptyText :: F.Expr
emptyText = F.ESym (F.SL "")

splitSymbol :: F.Expr -> (F.Expr, F.Expr)
splitSymbol s = (charTyLit (applySymbol "strToCode" [slice 0 (number 1)]),
                 strTyLit (slice 1 (applySymbol "strLen" [s])))
  where
    slice i len = applySymbol "subString" [s, number i, len]

unconsSymbol :: F.Expr -> ExprWriter F.Expr
unconsSymbol x = split <$> observeStr x
  where
    split s = F.EIte (F.EEq s emptyText) (unconsResult Nothing)
                  (unconsResult (Just (splitSymbol s)))

fact :: F.Expr -> ExprWriter F.Expr -> F.Expr
fact t observation = let (rhs, p) = runAndWriter observation in F.PImp p (F.EEq t rhs)

builtinFacts :: G.TyCon -> [F.Expr] -> F.Expr -> [F.Expr]
builtinFacts tc [x] result = case M.lookup tc builtins of
  Just (Unary compute inverse) ->
    fact result (compute x) : case inverse of
      Nothing -> []
      Just recover -> [fact x (recover result)]
  Just UnconsSymbol ->
    -- UnconsSymbolT1 and UnconsSymbolT2. Rebuild Just before using the
    -- selectors, since they also have values on nonmatching arguments.
    let pair = appTyArg result
        c = appTyArg (appTyFun pair)
        s = appTyArg pair
        nothing = F.EEq result (unconsResult Nothing)
        isPair = F.EEq result (unconsResult (Just (c,s)))
    in [ fact result (unconsSymbol x)
       , F.PImp nothing (F.EEq x (strTyLit emptyText))
       , F.PImp isPair (fact x (consSymbol c s))
       ]
  _ -> []
builtinFacts tc xs@[x,y] result = case M.lookup tc builtins of
  Just (Binary rules compute) ->
    let computation@(_, guard) = runAndWriter (compute x y)
        reductions = builtinReductions rules xs ++ [computation]
    in [F.PImp p (F.EEq result rhs) | (rhs,p) <- reductions] ++
       resultFacts tc x y result guard ++
       cancellationFacts tc x y result ++ powerFacts tc x y result
  Just ConsSymbol ->
    -- ConsSymbolT1 and ConsSymbolT2. A literal result is nonempty.
    let (s, known) = runAndWriter (observeStr result)
        (c, rest) = splitSymbol s
    in [ fact result (consSymbol x y)
       , F.PImp known (F.pAnd [F.PNot (F.EEq s emptyText), F.EEq x c, F.EEq y rest])
       ]
  _ -> []
builtinFacts _ _ _ = []

-- A literal result can determine the operands of a binary operation.
-- A stuck result can hide them. For instance, a proof from another module
-- can identify n + 1 with 1 + n even when n has no numeral.
--
-- Subtraction can cancel two unknown operands (n - n ~ 0). We can
-- invert it once either operand is known. A power with base zero or
-- one can be a literal without revealing its exponent.
resultFacts :: G.TyCon -> F.Expr -> F.Expr -> F.Expr -> F.Expr -> [F.Expr]
resultFacts tc x y result guard
  | tc == G.typeNatAddTyCon = [whenNat guard]
  | tc == G.typeNatSubTyCon = [whenNat (F.PImp (F.pOr [isNumTyLit x, isNumTyLit y]) guard)]
  | tc == G.typeNatMulTyCon = [whenNat (F.pOr [F.EEq x zero, F.EEq y zero, guard])]
  | tc == G.typeNatExpTyCon = [whenNat (F.pOr [F.EEq x zero, F.EEq x one, F.EEq y zero, guard])]
  | tc == G.typeSymbolAppendTyCon = [F.PImp (isStrTyLit result) guard]
  -- CmpNatT3, CmpCharT and CmpSymbolT also apply to unknown operands.
  | tc == G.typeNatCmpTyCon || tc == G.typeCharCmpTyCon || tc == G.typeSymbolCmpTyCon =
      [F.PImp (F.EEq result (tyCon G.promotedEQDataCon)) (F.EEq x y)]
  | otherwise = []
  where
    whenNat = F.PImp (isNumTyLit result)

zero, one :: F.Expr
zero = encodeLiteral (G.NumTyLit 0)
one  = encodeLiteral (G.NumTyLit 1)

-- For n ~ n + 1, reassociation gives n + 1 ~ n + 2. Cancelling
-- a nonliteral n would then equate 1 and 2. The same issue arises
-- for a cyclic symbol and an associative append.
cancellationFacts :: G.TyCon -> F.Expr -> F.Expr -> F.Expr -> [F.Expr]
cancellationFacts tc x y result
  -- axAddInjectivity (AddI-xx, -xy, -yx, -yy).
  | tc == G.typeNatAddTyCon =
      [known x (cancelLeft x y), known y (cancelLeft y x), offset x y result, offset y x result]
  -- SubI-xx, -yy. Guard both inverses by the minuend. A cycle
  -- n ~ n + 1 can give (n + 2) - 1 ~ (n + 2) - 2. Conversely,
  -- with u = 0 - 1, importing (u + 1) - 1 ~ u and cancelling 1
  -- would give u + 1 ~ 0. SubT below covers a finite difference.
  | tc == G.typeNatSubTyCon = [known x (cancelLeft x y), known x (cancelRight y x), restore, offset result y x]
  -- AppI-xx, -yy. Prefix and suffix cancellation need different inverses.
  | tc == G.typeSymbolAppendTyCon =
      [symbol x (cancelLeft x y), symbol y (cancelRight y x)]
  -- With n ~ n + 2, distribution gives 2*n ~ 2*(n+1) even when
  -- n and n+1 are distinct. The same cycle gives 4^n ~ 4^(n+1)
  -- by expanding powers of 4 as powers of 2. Use GHC's MulI and
  -- ExpI guards on finite inputs. The identity rules need no guard.
  | tc == G.typeNatMulTyCon =
      [known y (above 0 x (cancelLeft x y)), known x (above 0 y (cancelLeft y x))]
  | tc == G.typeNatExpTyCon =
      [known y (above 1 x (cancelLeft x y)), known x (above 0 y (cancelRight y x))]
  | otherwise = []
  where
    cancelLeft fixed other  = F.EEq (Representation.cancelLeft tc fixed result) other
    cancelRight fixed other = F.EEq (Representation.cancelRight tc fixed result) other
    known = F.PImp . isNumTyLit
    symbol = F.PImp . isStrTyLit
    greater n t = restrict (F.PAtom F.Lt (number n)) (observeNum t)
    above n t = F.PImp (execAndWriter (greater n t))

    -- For r ~ k + t, the ordinary cancellation already covers k = 1.
    -- With k > 1, either argument order gives the same predecessor
    -- t + (k - 1). This also applies to the sum recovered by SubT.
    remove = Representation.cancelLeft G.typeNatAddTyCon
    offset k t r = fact (remove one r) (smaller <$> greater 1 k)
      where smaller n = applyFamily G.typeNatAddTyCon [t, numTyLit (F.EBin F.Minus n (number 1))]

    -- SubT. A literal difference r gives r + y ~ x, even if neither
    -- operand is known. Cancel r in this sum, so two equal differences
    -- can also determine y. At zero the sum reduces immediately.
    restore = F.PImp (isNumTyLit result) (F.pAnd
      [ F.EEq x (F.EIte (F.EEq result zero) y (applyFamily G.typeNatAddTyCon [result, y]))
      , F.EEq (remove result x) y ])

-- Fixpoint has no portable exponentiation primitive. PLE can unfold
-- power when the exponent is known, or integerLog when the base and
-- result are known. Only a base greater than one has this inverse.
powerName, logName :: F.Symbol
powerName = typeSymbol "power"
logName   = typeSymbol "integerLog"

integerLog :: F.Expr -> F.Expr -> F.Expr
integerLog base value = numTyLit (applySymbol logName [base, value, number 0, base])

powerFacts :: G.TyCon -> F.Expr -> F.Expr -> F.Expr -> [F.Expr]
powerFacts tc x y result
  | tc == G.typeNatExpTyCon = [F.PImp condition (F.EEq y recovered)]
  | otherwise = []
  where
    inputs = (,) <$> (observeNum x <* observeNum y) <*> observeNum result
    (recovered, condition) = runAndWriter (uncurry integerLog <$> restrict (F.PAtom F.Lt (number 1) . fst) inputs)

powerEquations :: [F.Equation]
powerEquations =
  [ F.mkEquation powerName args power F.FInt
  , F.mkEquation logName (args ++ [(typeSymbol "count", F.FInt), (typeSymbol "threshold", F.FInt)]) logBody F.FInt
  ]
  where
    args = [(typeSymbol "base", F.FInt), (typeSymbol "n", F.FInt)]
    base = F.EVar (typeSymbol "base")
    n = F.EVar (typeSymbol "n")
    half = applySymbol powerName [base, F.EBin F.Div n (number 2)]
    square = F.EBin F.Times half half
    power = F.EIte (F.PAtom F.Le n (number 0)) (number 1) $
            F.EIte (F.EEq (F.EBin F.Mod n (number 2)) (number 0)) square (F.EBin F.Times base square)
    -- Count the powers of the base up to n. This keeps division by a
    -- symbolic base out of the query when solving for the base itself.
    -- An explicit count lets PLE distinguish successive calls without
    -- having to compare symbolic powers.
    count = F.EVar (typeSymbol "count")
    threshold = F.EVar (typeSymbol "threshold")
    stop = F.pOr [F.PAtom F.Le base (number 1), F.PAtom F.Le threshold (number 0), F.PAtom F.Lt n threshold]
    logBody = F.EIte stop count $
                 applySymbol logName [base, n, F.EBin F.Plus (number 1) count, F.EBin F.Times threshold base]

-- GHC's literal rules expect reduced operands. In particular, computing
-- AppendSymbol "a" (AppendSymbol "b" "c") needs no SMT string operations.
reduceBuiltin :: G.Type -> G.Type
reduceBuiltin t
  | Just (tc, ts) <- G.splitTyConApp_maybe t
  , Just fam <- G.isBuiltInSynFamTyCon_maybe tc
  , length ts == G.tyConArity tc
  , Just (_, _, rhs) <- G.tryMatchFam fam (map reduceBuiltin ts) = rhs
  | otherwise = t

builtinName :: G.TyCon -> F.Symbol
builtinName = tyConSymbol "builtin"

-- Under a forall, PLE substitutes the actual operands before inspecting
-- the guards. Sharing the equation also keeps nested calls linear in size.
builtinResult :: G.TyCon -> [F.Expr] -> F.Expr
builtinResult tc | M.member tc builtins = applySymbol (builtinName tc)
                 | otherwise           = applyFamily tc

builtinEquations :: [F.Equation]
builtinEquations = apartEquations ++ powerEquations ++ map equation (M.toList builtins)
  where
    left = (typeSymbol "left", typeSort)
    right = (typeSymbol "right", typeSort)
    x = F.EVar (fst left)
    y = F.EVar (fst right)
    equation (tc, ConsSymbol) = define tc [left, right] [runAndWriter (consSymbol x y)]
    equation (tc, UnconsSymbol) = define tc [left] [runAndWriter (unconsSymbol x)]
    equation (tc, Unary compute _) = define tc [left] [runAndWriter (compute x)]
    equation (tc, Binary rules compute) =
      define tc [left, right] (builtinReductions rules [x,y] ++ [runAndWriter (compute x y)])
    define tc args reductions = F.mkEquation (builtinName tc) args
      (selectEquation (applyFamily tc (map (F.EVar . fst) args)) reductions) typeSort
