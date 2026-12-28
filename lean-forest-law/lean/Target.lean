import Main

/-!
# Blocks of rows: a conditional statement

`ThickForestLaw` speaks about blocks of at most `k` rows whose row graph is a forest, and thin links
between the blocks. `ProcessLaw` is a statement on blocks with the bounds that forests have. Both
are only *definitions of statements*. Neither is proved here. `thick_of_process` proves that
`ProcessLaw` implies `ThickForestLaw`, and has `ProcessLaw` as an open hypothesis.
-/

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

/-- `P` is a law on the independent transversals of `G` that satisfies the energy bound for all
nonempty sets of rows. -/
def Good {I : Type*} [Fintype I] {d : ℕ} (G : SimpleGraph (I × Fin (2 * d)))
    (P : (I → Fin (2 * d)) → ℝ) : Prop :=
  (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧ (∀ z, P z ≠ 0 → ∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧
    ∀ S : Finset I, S.Nonempty →
      (d : ℝ) ^ S.card * ∑ y : S → Fin (2 * d), marginal P S y ^ 2 ≤ 1 / 2

variable {n d : ℕ}

/-- number of conflicts of a label with labels in other blocks -/
def out (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (v : Fin n × Fin (2 * d)) : ℕ :=
  {w | G.Adj v w ∧ block w.1 ≠ block v.1}.ncard

/-- Every label has at most `δ d` conflicts with any one row outside its block. -/
def ThinOutside (δ : ℝ) (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop :=
  ∀ v i, block i ≠ block v.1 → ({a | G.Adj v (i, a)}.ncard : ℝ) ≤ δ * d

/-- the conflicts inside the block `j` -/
def inner (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d))) (j : Fin n) :
    SimpleGraph ({i // block i = j} × Fin (2 * d)) :=
  G.comap fun v => (v.1.1, v.2)

/-- Blocks with thin links (statement, not proved here) -/
def ThickForestLaw : Prop :=
  ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n d : ℕ, 0 < d →
    ∀ (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d))),
      (∀ i a b, ¬ G.Adj (i, a) (i, b)) → (∀ v, (G.neighborSet v).ncard ≤ d) →
      (∀ j, Fintype.card {i // block i = j} ≤ k) →
      (∀ j, (rowsOf (inner block G j)).IsAcyclic) → ThinOutside δ block G → ∃ P, Good G P

/-- Blocks with the bounds of forests (statement, not proved here) -/
def ProcessLaw : Prop :=
  ∀ (k : ℕ) (M : ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ n d : ℕ, 0 < d →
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
        ∃ P, Good G P

/-- conflicts inside and outside the block -/
lemma inner_add_out (block : Fin n → Fin n) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ d) (j : Fin n) (i : {i // block i = j})
    (a : Fin (2 * d)) :
    ((inner block G j).neighborSet (i, a)).ncard + out block G (i.1, a) ≤ d := by
  have inj : Function.Injective
      (fun v : {i // block i = j} × Fin (2 * d) => ((v.1.1, v.2) : Fin n × Fin (2 * d))) :=
    fun v w h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) h2
  have dis : Disjoint ((fun v : {i // block i = j} × Fin (2 * d) =>
      ((v.1.1, v.2) : Fin n × Fin (2 * d))) '' (inner block G j).neighborSet (i, a))
      {w | G.Adj (i.1, a) w ∧ block w.1 ≠ block i.1} := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨_, h2⟩
    exact h2 (v.1.2.trans i.2.symm)
  have sub : (fun v : {i // block i = j} × Fin (2 * d) =>
      ((v.1.1, v.2) : Fin n × Fin (2 * d))) '' (inner block G j).neighborSet (i, a)
      ∪ {w | G.Adj (i.1, a) w ∧ block w.1 ≠ block i.1} ⊆ G.neighborSet (i.1, a) := by
    rintro w (⟨v, hv, rfl⟩ | ⟨h1, _⟩)
    · exact hv
    · exact h1
  have h := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ inj] at h
  exact h.trans (deg _)

/-- `ProcessLaw` implies `ThickForestLaw`. The hypothesis `ProcessLaw` is not proved here. -/
theorem thick_of_process (h : ProcessLaw) : ThickForestLaw := by
  intro k
  obtain ⟨δ, δ0, hδ⟩ := h k (4 ^ k)
  refine ⟨δ, δ0, fun n d hd block G rows deg size forest thin => ?_⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have key : ∀ j, ∃ ν : ({i // block i = j} → Fin (2 * d)) → ℝ, Good (inner block G j) ν ∧
      (∀ i a, ∑ z, (if z i = a then ν z else 0) = 1 / (2 * d)) ∧
      (∀ z, ν z ≤ 4 ^ k * (1 / (2 * d)) ^ Fintype.card {i // block i = j}) ∧
      (∀ T : Finset {i // block i = j}, T.Nonempty →
        (d : ℝ) ^ T.card * ∑ y : T → Fin (2 * d), marginal ν T y ^ 2
          * ∏ i : T, Wt ((out block G (i.1.1, y i) : ℝ) / d) ≤ 1387 / 2000) := by
    intro j
    have deg' : ∀ v, ((inner block G j).neighborSet v).ncard ≤ d := fun v =>
      (Nat.le_add_right _ _).trans (inner_add_out block G deg j v.1 v.2)
    obtain ⟨ν, h0, h1, h2, h3, h4, h5, h6⟩ := forest_law_weighted hd (inner block G j)
      (fun i a b => rows i.1 a b) deg' (forest j)
    refine ⟨ν, ⟨h0, h1, h3, fun S hS => ?_⟩, by convert h4, fun z => (h2 z).trans ?_, fun T hT => ?_⟩
    · have h := h5 S hS (fun _ _ => 1) fun i _ => one_weight hd (inner block G j) deg' i
      simp only [prod_const_one, mul_one] at h
      exact h
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (size j)) (by positivity)
    · have h := h6 T hT (fun i a => Wt ((out block G (i.1, a) : ℝ) / d)) fun i _ a => ?_
      · convert h
      have s : (((inner block G j).neighborSet (i, a)).ncard : ℝ) / d
          + (out block G (i.1, a) : ℝ) / d ≤ 1 := by
        rw [← add_div, div_le_one hd']
        exact_mod_cast inner_add_out block G deg j i a
      have o0 : 0 ≤ (out block G (i.1, a) : ℝ) / d := by positivity
      refine ⟨?_, ?_⟩
      · change 0 ≤ Wt ((out block G (i.1, a) : ℝ) / d)
        unfold Wt; positivity
      · change Wt ((out block G (i.1, a) : ℝ) / d)
          ≤ Wt (1 - ((inner block G j).neighborSet (i, a)).ncard / d)
        exact Wt_mono o0 (by linarith)
  choose ν g u b w using key
  exact hδ n d hd block G rows
    (fun v => (Nat.le_add_left _ _).trans (inner_add_out block G deg (block v.1) ⟨v.1, rfl⟩ v.2))
    size thin ν g u b w

end
end Thick

#print axioms Thick.thick_of_process
