// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample0: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, add(a, succ(b)), succ(add(b, a))) = intro(intro(intro(intro(ring))));

// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample1: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, mul(add(a, b), add(c, d)), add(add(mul(a, c), mul(a, d)), add(mul(b, c), mul(b, d)))) = intro(intro(intro(intro(ring))));

// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample2: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, mul(2, a), add(a, a)) = intro(intro(intro(intro(ring))));

