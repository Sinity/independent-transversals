# Lean 4 proof: Obstructions to splitting/surplus proofs of the Buys–Kang–Ozeki conjecture

Complete, unconditional Lean 4.37.1 proofs of Lemma 0 (complete-link contraction preserves $C(G)$), Theorem 2 (no surplus for $C(G)$ on $2^k$ rows with cuts $\ge d^2$ and $> 2e^{0.093n} d^n$ transversals), Theorem 3 and its consequence (removing cheap cuts and complete links does not reduce the conjecture across all $d$), and Theorem 4 (both count and weighted $C$ forms).

- **Statement:** `Statement.lean` (Mathlib definitions only: `LemmaZero`, `TheoremTwo`, `TheoremThree`, `ConsequenceThree`, `TheoremFour`, `TheoremFourC`).
- **Verification:** `Check.lean` connects every statement to its proof with axioms `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared by an independent AI session. No human mathematical review.
