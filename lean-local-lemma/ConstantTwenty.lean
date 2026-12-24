module

public import ConstantTen
public import LocalLemma.Corollaries
public import LocalLemma.Variables
public import OneLinkRows

/-!
# The local lemma with the constant 20, and few variables

The bounds of `LocalLemma` with the count `(d / 10) ^ n` in place of `(d / 20) ^ n`.

* `local_lemma_twenty`: there is no conflict with probability at least `20 ^ (-n)`.
* `few_variables`: at least `2 ^ (1 - n)` for at most seven variables.
* `listColourings_ten`, `rainbowMatchings_five`: the bounds `(d / 10) ^ n` and `((D - 1) / 5) ^ n`.
-/

@[expose] public section

namespace LocalLemma

open MeasureTheory ProbabilityTheory Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

theorem manyTransversals_twenty (n : ℕ) : ManyTransversals n 1 ((1 / 20) ^ n) := by
  intro d hd G hG _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [transversalCount_zero]
  · refine le_trans (le_of_eq ?_) (Transversals.uniform_count_ten hn hd G hG)
    rw [← mul_pow]
    congr 1
    ring

/-- At most seven rows. -/
theorem manyTransversals_few {n : ℕ} (hn : 1 ≤ n) (h7 : n ≤ 7) :
    ManyTransversals n 1 (2 * (1 / 2) ^ n) := by
  intro d _ G hG _
  have _ : NeZero n := ⟨by omega⟩
  let e (v : Σ _ : Fin n, Fin (2 * d)) : Fin n × Fin (2 * d) := (v.1, v.2)
  have he : e.Injective := fun u v h ↦
    Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)
  have h := OneLinkRows.bound_of_few_rows (d := d) (L := fun _ : Fin n ↦ Fin (2 * d))
    (by simpa using h7) (by simp) (G.comap e) fun v ↦ ?_
  · rw [Fintype.card_fin] at h
    have h1 : {x : Fin n → Fin (2 * d) | ∀ r s, r ≠ s →
        ¬ (G.comap e).Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = transversalCount n d G := by
      unfold transversalCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [e]
    rw [h1] at h
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr h)
    push_cast
    rw [mul_assoc, ← mul_pow]
    congr 2
    ring
  · refine le_trans ?_ (hG (e v))
    unfold degree
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn e (fun u hu ↦ ?_) he.injOn (Set.toFinite _)
    simpa using hu.2

section Probability

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {X : ∀ i, Ω → E i}
  {C : ∀ i j, E i → E j → Prop}

/-- **A local lemma with threshold one half**, with the constant 20. -/
theorem local_lemma_twenty (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    (1 / 20 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  prob_ge_of_manyTransversals_one hX hind hC hmeas (manyTransversals_twenty _) hsum

/-- **At most seven variables.** -/
theorem few_variables [Nonempty ι] (hι : Fintype.card ι ≤ 7) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hC : ∀ i j x y, C i j x y → C j i y x)
    (hmeas : ∀ i j, MeasurableSet {z : E i × E j | C i j z.1 z.2})
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∑ j ∈ univ.erase i, P.real {ω' | C i j (X i ω) (X j ω')} ≤ 1 / 2) :
    2 * (1 / 2 : ℝ) ^ Fintype.card ι ≤ P.real {ω | ∀ i j, i ≠ j → ¬ C i j (X i ω) (X j ω)} :=
  prob_ge_of_manyTransversals_one hX hind hC hmeas (manyTransversals_few Fintype.card_pos hι) hsum

end Probability

/-- **List colourings.** At least `(d / 10) ^ n` for every `d ≥ 1`. -/
theorem listColourings_ten {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V)
    (L : V → Finset C) {d : ℕ} (hd1 : 1 ≤ d) (hL : ∀ v, 2 * d ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 10) ^ Fintype.card V ≤ #(listColourings H L) :=
  listColourings_of_bound H L
    (fun G hG _ ↦ Transversals.uniform_count_ten Fintype.card_pos hd1 G hG) hL hd

/-- **Rainbow matchings.** At least `((D - 1) / 5) ^ n` matchings have one edge of each colour. -/
theorem rainbowMatchings_five {V W ι : Type*} [Fintype W] [Fintype ι] [Nonempty ι]
    (ends : W → Sym2 V) (colour : W → ι) {D : ℕ} (hD2 : 2 ≤ D)
    (hD : ∀ v, #{e | v ∈ ends e} ≤ D) (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (((D : ℝ) - 1) / 5) ^ Fintype.card ι ≤ #(rainbowMatchings ends colour) := by
  refine rainbowMatchings_of_bound ends colour (fun G hG ↦ ?_) hD hc
  refine le_trans (le_of_eq ?_)
    (Transversals.uniform_count_ten Fintype.card_pos (by omega) G hG)
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  congr 1
  push_cast
  ring

end LocalLemma
