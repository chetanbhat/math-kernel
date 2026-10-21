// A wrong equation between million-scale numerals is a type mismatch,
// not a fuel error: conversion compares numerals by value.
check(refl(Nat, 1000000)): Eq(Nat, 1000000, 1000001);
