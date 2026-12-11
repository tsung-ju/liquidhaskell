module Main where

import Test.Tasty
import ErrorFilterReportTests
import RTypeOpTests
import RefTypeSubstitutionTests (refTypeSubstitutionTests)
import TypeToLogicGHCTests (typeToLogicGHCTests)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Tests"
        (errorFilterReportTests ++ rTypeOpTests ++ [refTypeSubstitutionTests, typeToLogicGHCTests])
