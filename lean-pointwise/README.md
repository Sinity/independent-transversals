# Lean 4 proof: Flat and capped laws for systems with small local degrees

Complete, unconditional Lean 4.37.1 proof of Theorem 1.1 A (= Theorem 2.1) of `paper/pointwise.tex`.

- **Statement:** `Pointwise.ThinLinks` in `Pointwise/Statement.lean` (Mathlib definitions only).
- **Main theorem:** `Pointwise.thinLinks : Pointwise.ThinLinks` in `Pointwise/Main.lean`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared against `paper/pointwise.tex` by an independent AI session. No human mathematical review.
