module

public import FewRows.Equality
public import FewRows.PatternBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The case of equality from a certificate with exact patterns

If the bound is attained, all patterns with a positive coefficient have probability zero. For seven
rows, five such patterns and the group of one label show that the conflicts form a ring.

* `Group.mass_eq_half`: every label has conflict mass `1 / 2`.
* `hasRing_of_keyMean`: the five patterns.
* `eq_two_div_iff_of_keyMean`: the case of equality for simple graphs.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V]

section

variable {n : ℕ} [NeZero n] {G : ConflictGraph V (Fin n)}

/-- A group of labels in one row, with positive weight at the first label. -/
def Group.isRow (g : Group) : Bool :=
  g.edges.isEmpty && (Nat.beq g.mark 0 && (Nat.beq (Format.rowsOf g.labels) 0 &&
    (g.nonneg && Nat.blt 0 (g.label 0).weight)))

lemma Group.mass_eq_half {g : Group} {K : ℕ} (hg : g.isRow = true) (h : g.value G (K + 1) = 0)
    (pos : ∀ v, 0 < G.weight v) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) (u : V) :
    ∑ v, G.weight v * G.c u v = 1 / 2 := by
  simp only [isRow, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq, Nat.blt_eq] at hg
  obtain ⟨edges, mark, rows, nonneg, weight⟩ := hg
  have value_nonneg (x : ℕ) : 0 ≤ (g.label x).value := by
    unfold label Label.value
    by_cases hx : x < g.labels.length
    · have := List.all_eq_true.mp nonneg _ (List.getElem_mem hx)
      rw [List.getD_eq_getElem _ _ hx, ite_eq_right (by simpa using this)]
      exact Nat.cast_nonneg _
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
      simp
  have value_pos : 0 < (g.label 0).value := by
    refine (value_nonneg 0).lt_of_ne' ?_
    have : ((g.label 0).weight : ℝ) ≠ 0 := by exact_mod_cast weight.ne'
    unfold Label.value
    split_ifs
    exacts [neg_ne_zero.mpr this, this]
  have factor_nonneg (y : Fin (K + 1) → V) (x) : 0 ≤ G.indicator (edgeSet g.edges) y *
      G.factor g.mark y * (1 / 2 - G.mass (y x)) := mul_nonneg
    (mul_nonneg (G.indicator_nonneg _ y) (G.factor_nonneg _ y)) (sub_nonneg.mpr (G.sum_c_le _))
  have first := (sum_eq_zero_iff_of_nonneg fun (x : Fin (K + 1)) _ ↦ mul_nonneg (value_nonneg x)
    (G.mean_nonneg _ fun y ↦ factor_nonneg y x)).mp h 0 (mem_univ _)
  have mean := (mul_eq_zero.mp first).resolve_left value_pos.ne'
  have key := G.apply_eq_zero pos (f := fun _ y ↦ G.indicator (edgeSet g.edges) y *
    G.factor g.mark y * (1 / 2 - G.mass (y 0))) (fun _ y ↦ factor_nonneg y 0) mean
    (Equiv.swap 0 (G.row u)) (y := fun _ ↦ u) fun p ↦ by
      have : ConflictGraph.rowsFn n (K + 1) (Format.rowsOf g.labels) p = 0 := by
        have zero : octal 0 p = 0 := by rw [octal_eq, Nat.zero_div, Nat.zero_mod]
        rw [rows, ConflictGraph.rowsFn, zero]
        rfl
      rw [this, Equiv.swap_apply_left]
  have indicator : G.indicator (edgeSet g.edges) (fun _ : Fin (K + 1) ↦ u) = 1 :=
    ite_eq_left fun i j _ ↦ by simp [loop u u rfl, edges, edgeSet]
  have factor : G.factor g.mark (fun _ : Fin (K + 1) ↦ u) = 1 := by
    rw [mark]; simp [ConflictGraph.factor]
  rw [indicator, factor, one_mul, one_mul] at key
  exact (sub_eq_zero.mp key).symm

/-- Labels `l a` whose conflicts are given by `M` cannot exist, if the pattern in which every label
is repeated has probability zero. The place `i` of the pattern has the label `role i`. -/
lemma not_pattern {K m key : ℕ} (h : G.keyMean K key = 0) (high : key >>> 72 = 0)
    (pos : ∀ v, 0 < G.weight v) (π : Equiv.Perm (Fin n)) (l : Fin m → V) (row : Fin m → Fin n)
    (M : Fin m → Fin m → Bool) (role : Fin K → Fin m) (hl : ∀ a, G.row (l a) = π (row a))
    (hrow : ∀ i : Fin K, Fin.ofNat n (octal (key >>> 48) i) = row (role i))
    (hM : ∀ i j : Fin K, i < j → key.testBit (8 * i + j) = M (role i) (role j)) :
    ¬ ∀ a b, G.c (l a) (l b) = 1 ↔ M a b = true := by
  intro hc
  have := G.apply_eq_zero pos (f := fun _ y ↦ G.indicator
    (fun i j ↦ key.testBit (8 * i + j) = true) y * G.factor (key >>> 72) y)
    (fun _ y ↦ mul_nonneg (G.indicator_nonneg _ y) (G.factor_nonneg _ y)) h π (y := l ∘ role)
    fun p ↦ (hl _).trans (congrArg π (hrow p).symm)
  have indicator : G.indicator (fun i j ↦ key.testBit (8 * i + j) = true) (l ∘ role) = 1 :=
    ite_eq_left fun i j hij ↦ (hc _ _).trans (by rw [← hM i j hij])
  rw [indicator, high] at this
  simp [ConflictGraph.factor] at this

end

variable {G : ConflictGraph V (Fin 7)}

/-- Five patterns on seven labels with probability zero exclude everything but rings. -/
theorem hasRing_of_keyMean (pos : ∀ v, 0 < G.weight v)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (half : ∀ u, ∑ v, G.weight v * G.c u v = 1 / 2)
    (h₁ : G.keyMean 7 156797325040464978016 = 0) (h₂ : G.keyMean 7 156797395409209155680 = 0)
    (h₃ : G.keyMean 7 84163269837916758032 = 0) (h₄ : G.keyMean 7 84163269838186246240 = 0)
    (h₅ : G.keyMean 7 167317733493511831560 = 0) : G.HasRing := by
  have ne {u v : V} (h : G.c u v = 1) : G.row u ≠ G.row v := fun e ↦ by
    rw [loop u v e] at h
    exact zero_ne_one h
  have symm {u v : V} {a : ℝ} (h : G.c u v = a) : G.c v u = a := by rw [G.c_symm, h]
  have perm {r₀ r₁ r₂ : Fin 7} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) :
      ∃ π : Equiv.Perm (Fin 7), π 0 = r₀ ∧ π 1 = r₁ ∧ π 2 = r₂ :=
    ConflictGraph.exists_perm (by decide) (by decide) (by decide) h01 h02 h12
  have one_row (u v w : V) (h1 : G.c u v = 1) (h2 : G.c u w = 1) : G.row v = G.row w := by
    by_contra hvw
    obtain ⟨π, r0, r1, r2⟩ := perm (ne h1) (ne h2) hvw
    have hl : ∀ a, G.row (![u, v, w] a) = π (![0, 1, 2] a) := by
      simp [Fin.forall_fin_succ, r0, r1, r2]
    rcases G.c_eq v w with h | h
    · refine not_pattern h₁ (by decide) pos π ![u, v, w] ![0, 1, 2]
        ![![false, true, true], ![true, false, false], ![true, false, false]]
        ![0, 0, 0, 0, 0, 1, 2] hl (by decide) (by decide) ?_
      simp [Fin.forall_fin_succ, loop, h1, h2, h, symm h1, symm h2, symm h]
    · refine not_pattern h₂ (by decide) pos π ![u, v, w] ![0, 1, 2]
        ![![false, true, true], ![true, false, true], ![true, true, false]]
        ![0, 0, 0, 0, 0, 1, 2] hl (by decide) (by decide) ?_
      simp [Fin.forall_fin_succ, loop, h1, h2, h, symm h1, symm h2, symm h]
  -- a label in conflict with one row has no conflict in another row
  have other {u v w : V} (h : G.c u v = 1) (hvw : G.row v ≠ G.row w) : G.c u w = 0 :=
    (G.c_eq _ _).resolve_right fun h' ↦ hvw (one_row u v w h h')
  refine G.exists_ring (by decide) (by decide) loop half one_row
    (fun x x' y y' hx hy h1 h2 ↦ ?_) fun _ x x' y y' z z' hx hy hz h1 h2 h3 ↦ ?_
  · by_contra h
    have h := (G.c_eq _ _).resolve_right h
    obtain ⟨z, hz, hz'⟩ := G.exists_row_ne (by decide) (G.row x) (G.row y)
    obtain ⟨π, r0, r1, -⟩ := perm (ne h1) hz hz'
    have hl : ∀ a, G.row (![x, x', y, y'] a) = π (![0, 0, 1, 1] a) := by
      simp [Fin.forall_fin_succ, r0, r1, hx, hy]
    have hxx := loop _ _ hx
    have hyy := loop _ _ hy
    rcases G.c_eq x' y with h' | h'
    · refine not_pattern h₃ (by decide) pos π ![x, x', y, y'] ![0, 0, 1, 1]
        ![![false, false, true, false], ![false, false, false, true],
          ![true, false, false, false], ![false, true, false, false]]
        ![0, 1, 1, 1, 2, 3, 3] hl (by decide) (by decide) ?_
      simp [Fin.forall_fin_succ, loop, h1, h2, h, h', hxx, hyy, symm h1, symm h2, symm h, symm h',
        symm hxx, symm hyy]
    · refine not_pattern h₄ (by decide) pos π ![x, x', y, y'] ![0, 0, 1, 1]
        ![![false, false, true, false], ![false, false, true, true],
          ![true, true, false, false], ![false, true, false, false]]
        ![0, 1, 1, 1, 3, 2, 2] hl (by decide) (by decide) ?_
      simp [Fin.forall_fin_succ, loop, h1, h2, h, h', hxx, hyy, symm h1, symm h2, symm h, symm h',
        symm hxx, symm hyy]
  · have rxy := ne h1
    have ryz : G.row y ≠ G.row z := hy ▸ ne h2
    have rxz : G.row x ≠ G.row z := hx ▸ hz ▸ ne h3
    obtain ⟨π, r0, r1, r2⟩ := perm rxy rxz ryz
    have hl : ∀ a, G.row (![x, x', y, y', z, z'] a) = π (![0, 0, 1, 1, 2, 2] a) := by
      simp [Fin.forall_fin_succ, r0, r1, r2, hx, hy, hz]
    have e1 := loop _ _ hx
    have e2 := loop _ _ hy
    have e3 := loop _ _ hz
    have e4 : G.c x z = 0 := other h1 ryz
    have e5 : G.c x z' = 0 := other h1 (hz ▸ ryz)
    have e6 : G.c y z = 0 := other (symm h1) rxz
    have e7 : G.c y z' = 0 := other (symm h1) (hz ▸ rxz)
    have e8 : G.c y' x = 0 := other h2 rxz.symm
    have e9 : G.c y' x' = 0 := other h2 (hx ▸ rxz.symm)
    have e10 : G.c x' y = 0 := other h3 (hz ▸ ryz.symm)
    have e11 : G.c z x' = 0 := other (symm h2) (hy ▸ hx ▸ rxy.symm)
    have e12 : G.c z' y' = 0 := other (symm h3) (hx ▸ hy ▸ rxy)
    refine not_pattern h₅ (by decide) pos π ![x, x', y, y', z, z'] ![0, 0, 1, 1, 2, 2]
      ![![false, false, true, false, false, false], ![false, false, false, false, false, true],
        ![true, false, false, false, false, false], ![false, false, false, false, true, false],
        ![false, false, false, true, false, false], ![false, true, false, false, false, false]]
      ![0, 1, 1, 2, 3, 4, 5] hl (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, loop, h1, h2, h3, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      symm h1, symm h2, symm h3, symm e1, symm e2, symm e3, symm e4, symm e5, symm e6, symm e7,
      symm e8, symm e9, symm e10, symm e11, symm e12]

variable {L : Fin 7 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- **The case of equality** for weighted rows from a certificate with exact patterns. -/
theorem eq_two_div_iff_of_keyMean {D g free : ℕ} (hfree : IsFreeKey 7 free) (hD : 0 < D)
    (ratio : g * 2 ^ 7 = 2 * D) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (hasRing : g * (Nat.factorial 7 : ℝ) =
      D * (ofSimpleGraph nonneg total H conflicts).keyMean 7 free →
      (ofSimpleGraph nonneg total H conflicts).HasRing) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 7 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A :=
  eq_two_div_iff_of_hasRing nonneg total H conflicts fun eq ↦ hasRing
    ((keyMean_ofSimpleGraph le_rfl hfree hD ratio nonneg total H conflicts).2 eq)

end FewRows
