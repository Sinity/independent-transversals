module

public import Uncontract

/-! The statements of `Statement.lean` with their proofs, and the axioms they use. -/

@[expose] public section

open Uncontract

theorem lemma_zero : LemmaZero := lemmaZero

theorem theorem_two : TheoremTwo := theoremTwo

theorem theorem_three : TheoremThree := theoremThree

theorem consequence_three : ConsequenceThree := consequenceThree

theorem theorem_four : TheoremFour := theoremFour

theorem theorem_four_C : TheoremFourC := theoremFourC

#print axioms lemma_zero
#print axioms theorem_two
#print axioms theorem_three
#print axioms consequence_three
#print axioms theorem_four
#print axioms theorem_four_C
