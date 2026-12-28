import Trans
import Target

/-!
# `ProcessLaw`

The final theorems `processLaw : ProcessLaw` and `thickForestLaw : ThickForestLaw`. The statements
are the definitions in `Target.lean`, unchanged.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section

variable {n d : ℕ}

/-- the product space of equal weights -/
def flat (hd : 0 < d) : Sys (Fin n) (Fin (2 * d)) where
  α _ _ := 1 / (2 * d)
  α0 _ _ := by positivity
  α1 _ := by
    have h : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hd.ne')
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_one_div_cancel h
  C _ _ _ _ := False
  symm _ _ _ _ h := h
  irr _ _ _ h := h
  load i x := by simp

/-- the conflicts between the blocks -/
abbrev netOf (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d))) :
    Net (Fin n) (Fin n) (Fin (2 * d)) where
  β := block
  X := fun r t r' t' => G.Adj (r, t) (r', t') ∧ block r' ≠ block r
  symm := fun r t r' t' h => ⟨h.1.symm, h.2.symm⟩
  out := fun r t r' t' h => h.2.symm
  rk := Fin.val
  inj := Fin.val_injective

/-- **Theorem 7.1 of the paper for blocks with the bounds of forests**, with the marginals: the law of
the word on the block `j` is `ν j`. The hypotheses are those of `ProcessLaw`. -/
theorem processLaw_marginals : ∀ (k : ℕ) (M : ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ n d : ℕ, 0 < d →
    ∀ (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d))),
      (∀ i a b, ¬ G.Adj (i, a) (i, b)) → (∀ v, out block G v ≤ d) →
      (∀ j, Fintype.card {i // block i = j} ≤ k) → ThinOutside δ block G →
      ∀ ν : ∀ j, ({i // block i = j} → Fin (2 * d)) → ℝ,
        (∀ j, Good (inner block G j) (ν j)) →
        (∀ j i a, ∑ z, (if z i = a then ν j z else 0) = 1 / (2 * d)) →
        (∀ j z, ν j z ≤ M * (1 / (2 * d)) ^ Fintype.card {i // block i = j}) →
        (∀ j (T : Finset {i // block i = j}), T.Nonempty →
          (d : ℝ) ^ T.card * ∑ y : T → Fin (2 * d), marginal (ν j) T y ^ 2
            * ∏ i : T, Wt ((out block G (i.1.1, y i) : ℝ) / d) ≤ 1387 / 2000) →
        ∃ P, Good G P ∧ ∀ j z, (∑ x : Fin n → Fin (2 * d),
          if (fun i : {i // block i = j} => x i.1) = z then P x else 0) = ν j z := by
  intro k M
  obtain ⟨δ, δ0, hδ⟩ := gen_law (k := max k 1) (le_max_right _ _) (K := max M 1) (le_max_right _ _)
  refine ⟨δ, δ0, fun n d hd block G rows deg size thin ν good uni bd en => ?_⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  haveI : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have s1 : ∀ v, (univ.filter fun i => block i = v).card ≤ max k 1 := fun v => by
    refine le_trans (le_of_eq ?_) ((size v).trans (le_max_left _ _))
    exact (Fintype.card_subtype _).symm
  have s2 : ∀ r t, ((univ.filter fun q : Fin n × Fin (2 * d) =>
      G.Adj (r, t) (q.1, q.2) ∧ block q.1 ≠ block r).card : ℝ)
      ≤ (out block G (r, t) : ℝ) / d * d := fun r t => by
    rw [div_mul_cancel₀ _ hd'.ne']
    refine Nat.cast_le.2 (le_of_eq ?_)
    unfold out
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp
  have s3 : ∀ r t r', ((univ.filter fun q : Fin n × Fin (2 * d) =>
      (G.Adj (r, t) (q.1, q.2) ∧ block q.1 ≠ block r) ∧ q.1 = r').card : ℝ) ≤ δ * d :=
    fun r t r' => by
      by_cases h : block r' = block r
      · have : (univ.filter fun q : Fin n × Fin (2 * d) =>
            (G.Adj (r, t) (q.1, q.2) ∧ block q.1 ≠ block r) ∧ q.1 = r') = ∅ :=
          filter_eq_empty_iff.2 fun q _ h1 => h1.1.2 (h1.2 ▸ h)
        rw [this, card_empty, Nat.cast_zero]; positivity
      · refine le_trans (Nat.cast_le.2 ?_) (thin (r, t) r' h)
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn Prod.snd (fun q hq => ?_) (fun q hq q' hq' h1 => ?_)
          (Set.toFinite _)
        · have := (mem_filter.1 (mem_coe.1 hq)).2
          rw [← this.2]; exact this.1.1
        · have h3 := (mem_filter.1 (mem_coe.1 hq)).2.2
          have h4 := (mem_filter.1 (mem_coe.1 hq')).2.2
          exact Prod.ext (h3.trans h4.symm) h1
  have u1 : ∀ j (i : {i // block i = j}) a, ∑ z, ν j z * ind (z i = a) = 1 / (2 * (d : ℝ)) :=
    fun j i a => by
      rw [← uni j i a]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z i = a
      · rw [ind_true h, ite_eq_left h, mul_one]
      · rw [ind_false h, ite_eq_right h, mul_zero]
  have b1 : ∀ j z, ν j z ≤ max M 1 * (1 / (2 * (d : ℝ))) ^ Fintype.card {i // block i = j} :=
    fun j z => (bd j z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨Λ, l0, l1, l2, l3, l4, l5⟩ := hδ (Fin n) (Fin n) (Fin (2 * d)) (netOf block G) (flat hd) d
    hd' (fun _ _ => rfl) (fun r t => (out block G (r, t) : ℝ) / d) ν (fun r t => by positivity)
    (fun r t => by rw [div_le_one hd']; exact_mod_cast deg _) (by convert s1) (by convert s2)
    (by convert s3) (fun j => (good j).1) (fun j => by convert (good j).2.1) (by convert u1)
    (by convert b1) (fun j T hT => by convert en j T hT)
    (fun j T hT => by convert (good j).2.2.2 T hT)
  refine ⟨Λ, ⟨l0, by convert l1, fun z hz i j hadj => ?_, fun A hA => by convert l5 A hA⟩,
    fun j z => ?_⟩
  · by_cases hij : block j = block i
    · exact (good (block i)).2.2.1 _ (l3 z hz (block i)) ⟨i, rfl⟩ ⟨j, hij⟩ hadj
    · exact l2 z hz i j ⟨hadj, hij⟩
  · have h1 := l4 j fun u => ind (u = z)
    have h2 : ∑ u, ν j u * ind (u = z) = ν j z := by
      rw [sum_eq_single z]
      · rw [ind_true rfl, mul_one]
      · intro u _ hu; rw [ind_false hu, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    have h3 : ∑ x : Fin n → Fin (2 * d), Λ x * ind ((fun i : {i // block i = j} => x i.1) = z)
        = ν j z := by
      refine Eq.trans ?_ h2
      convert h1
    rw [← h3]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : (fun i : {i // block i = j} => x i.1) = z
    · rw [ite_eq_left h, ind_true h, mul_one]
    · rw [ite_eq_right h, ind_false h, mul_zero]

/-- **`ProcessLaw` holds.** -/
theorem processLaw : ProcessLaw := fun k M => by
  obtain ⟨δ, δ0, h⟩ := processLaw_marginals k M
  refine ⟨δ, δ0, fun n d hd block G rows deg size thin ν good uni bd en => ?_⟩
  obtain ⟨P, hP, -⟩ := h n d hd block G rows deg size thin ν good uni bd en
  exact ⟨P, hP⟩

/-- **Theorem 1.1.D of the paper.** -/
theorem thickForestLaw : ThickForestLaw := thick_of_process processLaw

end
end Thick

#print axioms Thick.processLaw_marginals
#print axioms Thick.processLaw
#print axioms Thick.thickForestLaw
