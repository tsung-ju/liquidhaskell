module Main where

import Test.Tasty
import ErrorFilterReportTests
import RefTypeSubstitutionTests (refTypeSubstitutionTests)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Tests"
        (refTypeSubstitutionTests : errorFilterReportTests)
