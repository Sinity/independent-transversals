module

public import OneFreeRow.OneRow
public import OneFreeRow.Total
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trees of rows after deletions

Let the rows form a forest, let row `r` have mass `2 - b r` with `b r ≥ 0`, and let the sum `T` of
all `b r` be at most `1`. With at least three rows the weighted count is at least `2 - T`.

We remove leaves one at a time. Every remaining row carries a weight, the contribution of the
rows removed at it. A row without a weight is *plain*. A plain leaf is moved into the weight of its
neighbour. A leaf with a weight is deleted, and its neighbour loses some mass instead.
-/

@[expose] public section

namespace OneFreeRow

open Finset

/-- A finite forest with at least two vertices has two vertices with at most one neighbour. -/
theorem exists_two_leaves {W : Type*} [Finite W] [Nontrivial W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ∃ w₁ w₂, w₁ ≠ w₂ ∧ (∀ a b, H.Adj w₁ a → H.Adj w₁ b → a = b) ∧
      ∀ a b, H.Adj w₂ a → H.Adj w₂ b → a = b := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨T, hHT, -, hT⟩ :=
    (SimpleGraph.connected_top (V := W)).exists_isTree_le_of_le_of_isAcyclic le_top hH
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hu hv
  exact ⟨u, v, huv, fun a b ha hb ↦ hu.unique (hHT ha) (hHT hb),
    fun a b ha hb ↦ hv.unique (hHT ha) (hHT hb)⟩

/-- Two adjacent rows with weights: the count is at least `2` minus all parameters. -/
theorem Loaded.sum_pair_ge {V : Type*} [Fintype V] {m g ρ m' g' ρ' : V → ℝ} {a b a' b' : ℝ}
    {k : V → V → ℝ} (h : Loaded m g ρ a) (h' : Loaded m' g' ρ' a') (hm : ∀ w, 0 ≤ m w)
    (hm' : ∀ y, 0 ≤ m' y) (hb : ∑ w, m w = 2 - b) (hb' : ∑ y, m' y = 2 - b') (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (ha0' : 0 ≤ a') (hb0' : 0 ≤ b') (hle : a + b ≤ a' + b')
    (hsum : a + b + (a' + b') ≤ 1) (hρ' : ∀ y, 0 ≤ ρ' y) (hk : ∀ w y, 0 ≤ k w y)
    (hk1 : ∀ w y, k w y ≤ 1) (hw : ∀ w, ρ w ≤ 1)
    (hy : ∀ y, ρ' y + ∑ w, m w * (1 - k w y) ≤ 1) :
    2 - (a + b + (a' + b')) ≤ ∑ y, m' y * g' y * ∑ w, m w * g w * k w y := by
  set x : V → ℝ := fun y ↦ ∑ w, m w * (1 - k w y) with hx
  have hx0 : ∀ y, 0 ≤ x y := fun y ↦
    sum_nonneg fun w _ ↦ mul_nonneg (hm w) (by linarith [hk1 w y])
  have hinner : ∀ y, (1 - (a + b)) * (2 - x y) ≤ ∑ w, m w * g w * k w y := by
    intro y
    have h1 : ∑ w, m w * k w y = 2 - b - x y := by
      simp only [hx, mul_sub, mul_one, sum_sub_distrib, hb]
      ring
    calc (1 - (a + b)) * (2 - x y) ≤ (1 - a) * ∑ w, m w * k w y := by
          rw [h1]
          nlinarith [mul_nonneg hb0 (show 0 ≤ 1 + a - x y by linarith [hy y, hρ' y])]
      _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun w _ ↦ ?_
          have h2 : 1 - a ≤ g w := by linarith [h.ge w, hw w]
          nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (hm w) (hk w y))]
  have hg0 : ∀ y, 0 ≤ g' y := fun y ↦ by linarith [h'.ge y, hy y, hx0 y]
  have hstar : (2 - a') * ((∑ y, m' y) * (1 - 0) - (a' - 0)) ≤ ∑ y, m' y * (g' y * (2 - x y)) :=
    sum_mul_ge_of_two_leaves (r := x) hm' le_rfl ha0' (by linarith) hρ' hx0 hy
      (fun y ↦ by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_right (h'.ge y) (by linarith [hy y, hρ' y])) h'.sum_le
  rw [hb'] at hstar
  have hC : 0 ≤ 1 - (a + b) := by linarith
  calc 2 - (a + b + (a' + b'))
      ≤ (1 - (a + b)) * ((2 - a') * ((2 - b') * (1 - 0) - (a' - 0))) := by
        have h1 : (2 - (a' + b')) * (2 - (a' + b'))
            ≤ (2 - a') * ((2 - b') * (1 - 0) - (a' - 0)) := by
          nlinarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hC)
        have hC0 : 0 ≤ a + b := add_nonneg ha0 hb0
        generalize a + b = C at *
        generalize hS : a' + b' = S at *
        rcases le_total S (1 / 2) with h2 | h2
        · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (1 - S) * (3 - S) by nlinarith),
            mul_nonneg (show 0 ≤ S by linarith) (show 0 ≤ 1 / 2 - S by linarith),
            mul_nonneg (mul_nonneg (show 0 ≤ S by linarith) (show 0 ≤ S by linarith))
              (show 0 ≤ 1 / 2 - S by linarith)]
        · nlinarith [mul_nonneg (show 0 ≤ 1 - S - C by linarith)
              (show 0 ≤ (1 - S) * (3 - S) by nlinarith),
            mul_nonneg (show 0 ≤ S - 1 / 2 by linarith) (show 0 ≤ 1 - S by linarith),
            mul_nonneg (mul_nonneg (show 0 ≤ S - 1 / 2 by linarith) (show 0 ≤ 1 - S by linarith))
              (show 0 ≤ 1 - S by linarith)]
    _ ≤ (1 - (a + b)) * ∑ y, m' y * (g' y * (2 - x y)) := mul_le_mul_of_nonneg_left hstar hC
    _ = ∑ y, m' y * g' y * ((1 - (a + b)) * (2 - x y)) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ ≤ _ := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hinner y) (mul_nonneg (hm' y) (hg0 y))

/-- Masses, weights and their parameters for all rows. -/
structure Rows (R V : Type*) where
  /-- The masses of the labels. -/
  m : R → V → ℝ
  /-- The weights: the contribution of the rows already removed. -/
  g : R → V → ℝ
  /-- A bound for the mass of the neighbours in the rows already removed. -/
  ρ : R → V → ℝ
  /-- The parameters of the weights. -/
  a : R → ℝ

namespace Rows

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R]

/-- The mass of the neighbours in row `s` of the label `v` of row `r`. -/
noncomputable def nbr (S : Rows R V) (K : R → V → R → V → Prop) (r : R) (v : V) (s : R) : ℝ :=
  ∑ w, S.m s w * (1 - free K r v s w)

/-- A row to which no leaf has been attached. -/
def Plain (S : Rows R V) (r : R) : Prop := S.a r = 0 ∧ (∀ v, S.ρ r v = 0) ∧ ∀ v, S.g r v = 1

/-- The mass missing in the row `r`, including the rows already removed at `r`. -/
def deficit (S : Rows R V) (r : R) : ℝ := S.a r + (2 - ∑ v, S.m r v)

/-- The products of masses and weights in the rows of `A`, and the law `u` in the other rows. -/
def density (S : Rows R V) (A : Finset R) (u : V → ℝ) (r : R) (v : V) : ℝ :=
  if r ∈ A then S.m r v * S.g r v else u v

/-- The conditions that are kept while leaves are removed. -/
structure Valid (S : Rows R V) (K : R → V → R → V → Prop) (A : Finset R) : Prop where
  m_nonneg : ∀ r v, 0 ≤ S.m r v
  g_nonneg : ∀ r v, 0 ≤ S.g r v
  ρ_nonneg : ∀ r v, 0 ≤ S.ρ r v
  a_nonneg : ∀ r, 0 ≤ S.a r
  mass_le : ∀ r, ∑ v, S.m r v ≤ 2
  budget : ∀ r ∈ A, ∀ v, S.ρ r v + ∑ s ∈ A, S.nbr K r v s ≤ 1
  kind : ∀ r ∈ A, S.Plain r ∨ Loaded (S.m r) (S.g r) (S.ρ r) (S.a r)
  sum_deficit_le : ∑ r ∈ A, S.deficit r ≤ 1

variable {S : Rows R V} {K : R → V → R → V → Prop} {A : Finset R} {W Y : R}

omit [Fintype R] [DecidableEq R] in
theorem Valid.nbr_nonneg (h : S.Valid K A) (r : R) (v : V) (s : R) : 0 ≤ S.nbr K r v s :=
  sum_nonneg fun w _ ↦ mul_nonneg (h.m_nonneg s w) (by linarith [free_le_one (K := K) r v s w])

omit [Fintype R] [DecidableEq R] in
theorem Valid.deficit_nonneg (h : S.Valid K A) (r : R) : 0 ≤ S.deficit r :=
  add_nonneg (h.a_nonneg r) (by linarith [h.mass_le r])

omit [Fintype R] [DecidableEq R] in
theorem Valid.budget_two (h : S.Valid K A) {r s : R} (hr : r ∈ A) (hs : s ∈ A) (v : V) :
    S.ρ r v + S.nbr K r v s ≤ 1 := by
  have := single_le_sum (f := fun s ↦ S.nbr K r v s) (fun s _ ↦ h.nbr_nonneg r v s) hs
  linarith [h.budget r hr v]

omit [Fintype R] in
theorem sum_erase_add_add (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y) (f : R → ℝ) :
    ∑ r ∈ A, f r = f W + (f Y + ∑ r ∈ (A.erase W).erase Y, f r) := by
  rw [add_sum_erase _ _ (mem_erase.mpr ⟨hWY.symm, hY⟩), add_sum_erase _ _ hW]

omit [Fintype R] in
theorem Valid.deficit_add_le (h : S.Valid K A) (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y) :
    S.deficit W + S.deficit Y ≤ 1 := by
  have h1 := h.sum_deficit_le
  rw [sum_erase_add_add hW hY hWY] at h1
  have h2 : 0 ≤ ∑ r ∈ (A.erase W).erase Y, S.deficit r := sum_nonneg fun r _ ↦ h.deficit_nonneg r
  linarith

omit [Fintype R] [Fintype V] [DecidableEq R] in
theorem free_comm (hK : ∀ {r v s w}, K r v s w → K s w r v) (r : R) (v : V) (s : R) (w : V) :
    free K r v s w = free K s w r v := by
  unfold free
  by_cases h : K r v s w
  · rw [ite_eq_left h, ite_eq_left (hK h)]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hK h')]

/-- The mass of the completions in `W` of the label `y` of row `Y`. -/
noncomputable def completions (S : Rows R V) (K : R → V → R → V → Prop) (W Y : R) (y : V) : ℝ :=
  ∑ w, S.m W w * S.g W w * free K W w Y y

omit [Fintype R] [DecidableEq R] in
theorem Valid.completions_nonneg (h : S.Valid K A) (W Y : R) (y : V) :
    0 ≤ S.completions K W Y y := sum_nonneg fun _ _ ↦
  mul_nonneg (mul_nonneg (h.m_nonneg _ _) (h.g_nonneg _ _)) (free_nonneg _ _ _ _)

theorem total_density_eq (hK : ∀ {r v s w}, K r v s w → K s w r v)
    (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y)
    (hleaf : ∀ s ∈ A, ∀ v w, K W v s w → s = Y) {u : V → ℝ} (hu : ∑ v, u v = 1) :
    total K A (S.density A u) = total K (A.erase W) fun r v ↦
      if r = Y then S.m Y v * S.g Y v * S.completions K W Y v
      else S.density (A.erase W) u r v := by
  rw [total_eq_total_erase hK hW hY hWY hleaf hu]
  congr 1
  funext r v
  by_cases hrY : r = Y
  · subst hrY
    simp [density, hY, hW, completions]
  by_cases hrW : r = W
  · subst hrW
    simp [density, hrY]
  · simp [density, hrY, hrW]

/-- **Moving a plain leaf** into the weight of its neighbour. -/
theorem Valid.exists_attach (h : S.Valid K A) (hK : ∀ {r v s w}, K r v s w → K s w r v)
    (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y)
    (hleaf : ∀ s ∈ A, ∀ v w, K W v s w → s = Y) (hplain : S.Plain W) {u : V → ℝ}
    (hu : ∑ v, u v = 1) :
    ∃ S' : Rows R V, S'.Valid K (A.erase W) ∧
      ∑ r ∈ A.erase W, S'.deficit r = ∑ r ∈ A, S.deficit r ∧
      total K (A.erase W) (S'.density (A.erase W) u) = total K A (S.density A u) ∧
      Loaded (S'.m Y) (S'.g Y) (S'.ρ Y) (S'.a Y) ∧
      (¬ S.Plain Y → Double (S'.m Y) (S'.g Y) (S'.a Y)) := by
  obtain ⟨ha, hρ, hg⟩ := hplain
  set b := 2 - ∑ v, S.m W v with hb
  have hb0 : 0 ≤ b := by linarith [h.mass_le W]
  have hdW : S.deficit W = b := by rw [deficit, ha, zero_add]
  have hle := h.deficit_add_le hW hY hWY
  rw [hdW, deficit] at hle
  have hmY := h.mass_le Y
  have hcomp : ∀ y, S.completions K W Y y = 2 - b - S.nbr K Y y W := by
    intro y
    simp only [completions, nbr, hg, mul_one, mul_sub, sum_sub_distrib,
      free_comm hK Y y W]
    ring
  have hleafW : Loaded (S.m Y) (S.completions K W Y) (fun y ↦ S.nbr K Y y W) b := by
    refine ⟨fun y ↦ (hcomp y).ge, ?_⟩
    calc ∑ y, S.m Y y * S.nbr K Y y W = ∑ w, S.m W w * S.nbr K W w Y := by
          simp only [nbr, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun w _ ↦ sum_congr rfl fun y _ ↦ ?_
          rw [free_comm hK Y y W]; ring
      _ ≤ ∑ w, S.m W w * 1 := sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (by linarith [h.budget_two hW hY w, h.ρ_nonneg W w]) (h.m_nonneg W w)
      _ = 2 - b := by simp [hb]
  have hbudget := h.budget_two hY hW
  -- The new weight of `Y`.
  obtain ⟨ρ', h0, h1, h2, h3⟩ : ∃ ρ' : V → ℝ, (∀ v, 0 ≤ ρ' v) ∧
      (∀ v, ρ' v ≤ S.ρ Y v + S.nbr K Y v W) ∧
      Loaded (S.m Y) (fun v ↦ S.g Y v * S.completions K W Y v) ρ' (S.a Y + b) ∧
      (¬ S.Plain Y → Double (S.m Y) (fun v ↦ S.g Y v * S.completions K W Y v) (S.a Y + b)) := by
    by_cases hp : S.Plain Y
    · refine ⟨_, (h.nbr_nonneg Y · W), fun v ↦ by linarith [h.ρ_nonneg Y v], ?_,
        fun h ↦ absurd hp h⟩
      obtain ⟨haY, -, hgY⟩ := hp
      simpa only [haY, hgY, zero_add, one_mul] using hleafW
    · obtain ⟨ρ', h0, h1, h2, h3⟩ := ((h.kind Y hY).resolve_left hp).mul hleafW
        (h.m_nonneg Y) hmY (h.a_nonneg Y) hb0 (by linarith) (h.ρ_nonneg Y)
        (h.nbr_nonneg Y · W) hbudget
      exact ⟨ρ', h0, h1, h2, fun _ ↦ h3⟩
  let S' : Rows R V :=
    { m := S.m
      g := Function.update S.g Y fun v ↦ S.g Y v * S.completions K W Y v
      ρ := Function.update S.ρ Y ρ'
      a := Function.update S.a Y (S.a Y + b) }
  have hnbr : ∀ r v s, S'.nbr K r v s = S.nbr K r v s := fun _ _ _ ↦ rfl
  have hdef : ∑ r ∈ A.erase W, S'.deficit r = ∑ r ∈ A, S.deficit r := by
    rw [sum_erase_add_add hW hY hWY, ← add_sum_erase _ _ (mem_erase.mpr ⟨hWY.symm, hY⟩), hdW]
    have h4 : S'.deficit Y = b + S.deficit Y := by
      simp only [deficit, S', Function.update_self]; ring
    have h5 : ∑ r ∈ (A.erase W).erase Y, S'.deficit r
        = ∑ r ∈ (A.erase W).erase Y, S.deficit r := by
      refine sum_congr rfl fun r hr ↦ ?_
      simp only [deficit, S', Function.update_of_ne (ne_of_mem_erase hr)]
    rw [h4, h5]; ring
  refine ⟨S', ⟨h.m_nonneg, fun r v ↦ ?_, fun r v ↦ ?_, fun r ↦ ?_, h.mass_le, fun r hr v ↦ ?_,
    fun r hr ↦ ?_, hdef.trans_le h.sum_deficit_le⟩, hdef, ?_, ?_, ?_⟩
  · by_cases hr : r = Y
    · subst hr
      simp only [S', Function.update_self]
      exact mul_nonneg (h.g_nonneg _ _) (h.completions_nonneg _ _ _)
    · simp only [S', Function.update_of_ne hr]; exact h.g_nonneg _ _
  · by_cases hr : r = Y
    · subst hr; simp only [S', Function.update_self]; exact h0 v
    · simp only [S', Function.update_of_ne hr]; exact h.ρ_nonneg _ _
  · by_cases hr : r = Y
    · subst hr; simp only [S', Function.update_self]; exact add_nonneg (h.a_nonneg _) hb0
    · simp only [S', Function.update_of_ne hr]; exact h.a_nonneg _
  · simp only [hnbr]
    have h4 := h.budget r (mem_of_mem_erase hr) v
    rw [← add_sum_erase _ _ hW] at h4
    by_cases hrY : r = Y
    · subst hrY
      simp only [S', Function.update_self]
      linarith [h1 v]
    · simp only [S', Function.update_of_ne hrY]
      linarith [h.nbr_nonneg r v W]
  · by_cases hrY : r = Y
    · subst hrY
      right
      simpa only [S', Function.update_self] using h2
    · have h4 := h.kind r (mem_of_mem_erase hr)
      simpa only [Plain, S', Function.update_of_ne hrY] using h4
  · rw [total_density_eq hK hW hY hWY hleaf hu]
    congr 1
    funext r v
    by_cases hrY : r = Y
    · subst hrY
      simp only [density, S', Function.update_self, ite_true, mem_erase.mpr ⟨hWY.symm, hY⟩]
      ring
    · simp only [density, S', Function.update_of_ne hrY, ite_eq_right hrY]
  · simpa only [S', Function.update_self] using h2
  · simpa only [S', Function.update_self] using h3

/-- **Deleting a leaf with a weight.** The next row loses at most the deficit of the leaf. -/
theorem Valid.exists_absorb (h : S.Valid K A) (hK : ∀ {r v s w}, K r v s w → K s w r v)
    (hW : W ∈ A) (hY : Y ∈ A) (hWY : W ≠ Y)
    (hleaf : ∀ s ∈ A, ∀ v w, K W v s w → s = Y)
    (hload : Loaded (S.m W) (S.g W) (S.ρ W) (S.a W)) {u : V → ℝ} (hu0 : ∀ v, 0 ≤ u v)
    (hu : ∑ v, u v = 1) :
    ∃ S' : Rows R V, S'.Valid K (A.erase W) ∧
      ∑ r ∈ A.erase W, S'.deficit r ≤ ∑ r ∈ A, S.deficit r ∧
      total K (A.erase W) (S'.density (A.erase W) u) ≤ total K A (S.density A u) ∧
      (∀ r v, S'.m r v ≤ S.m r v) ∧ S'.g = S.g ∧ S'.ρ = S.ρ ∧ S'.a = S.a := by
  classical
  set f := S.completions K W Y with hf
  have hf0 : ∀ y, 0 ≤ f y := h.completions_nonneg W Y
  set m' : V → ℝ := fun y ↦ S.m Y y * min 1 (f y) with hm'
  have hm0 : ∀ y, 0 ≤ m' y := fun y ↦ mul_nonneg (h.m_nonneg Y y) (le_min zero_le_one (hf0 y))
  have hm1 : ∀ y, m' y ≤ S.m Y y := fun y ↦
    mul_le_of_le_one_right (h.m_nonneg Y y) (min_le_left _ _)
  have hle := h.deficit_add_le hW hY hWY
  have hdY := h.deficit_nonneg Y
  -- The lost mass.
  have hloss : ∑ y, S.m Y y - ∑ y, m' y ≤ S.deficit W := by
    set p : V → ℝ := fun y ↦ if f y < 1 then S.m Y y else 0 with hp
    have hp0 : ∀ y, 0 ≤ p y := fun y ↦ by
      simp only [hp]; split_ifs; exacts [h.m_nonneg Y y, le_rfl]
    have hp1 : ∀ y, p y ≤ S.m Y y := fun y ↦ by
      simp only [hp]; split_ifs; exacts [le_rfl, h.m_nonneg Y y]
    have h1 := hload.sum_completions_ge (b := 2 - ∑ v, S.m W v) (p := p)
      (k := fun w y ↦ free K W w Y y) (h.m_nonneg W) (by ring) (by linarith [h.mass_le W])
      (h.a_nonneg W) (by rw [deficit] at hle; linarith) (h.ρ_nonneg W) hp0
      ((sum_le_sum fun y _ ↦ hp1 y).trans (h.mass_le Y)) (fun w y ↦ free_nonneg _ _ _ _)
      (fun w y ↦ free_le_one _ _ _ _) (fun w ↦ ?_) (fun y ↦ ?_)
    · have h2 : ∑ y, S.m Y y - ∑ y, m' y = ∑ y, p y - ∑ y, p y * f y := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [hm', hp]
        split_ifs with hy
        · rw [min_eq_right hy.le]
        · rw [min_eq_left (not_lt.mp hy)]; ring
      rw [h2, deficit]
      have h3 : ∑ y, p y * f y = ∑ y, p y * ∑ w, S.m W w * S.g W w * free K W w Y y := rfl
      linarith
    · refine le_trans ?_ (h.budget_two hW hY w)
      gcongr
      refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hp1 y) ?_
      linarith [free_le_one (K := K) W w Y y]
    · have h2 := h.budget_two hY hW y
      have h3 : S.nbr K Y y W = ∑ w, S.m W w * (1 - free K W w Y y) :=
        sum_congr rfl fun w _ ↦ by rw [free_comm hK Y y W]
      linarith [h.ρ_nonneg Y y]
  let S' : Rows R V := { S with m := Function.update S.m Y m' }
  have hmle : ∀ r v, S'.m r v ≤ S.m r v := by
    intro r v
    by_cases hr : r = Y
    · subst hr; simp only [S', Function.update_self]; exact hm1 v
    · simp only [S', Function.update_of_ne hr]; exact le_rfl
  have hmnn : ∀ r v, 0 ≤ S'.m r v := by
    intro r v
    by_cases hr : r = Y
    · subst hr; simp only [S', Function.update_self]; exact hm0 v
    · simp only [S', Function.update_of_ne hr]; exact h.m_nonneg r v
  have hdef : ∑ r ∈ A.erase W, S'.deficit r ≤ ∑ r ∈ A, S.deficit r := by
    rw [sum_erase_add_add hW hY hWY, ← add_sum_erase _ _ (mem_erase.mpr ⟨hWY.symm, hY⟩)]
    have h4 : S'.deficit Y ≤ S.deficit W + S.deficit Y := by
      have : S'.deficit Y = S.a Y + (2 - ∑ y, m' y) := by
        simp only [deficit, S', Function.update_self]
      rw [this]
      have : S.deficit Y = S.a Y + (2 - ∑ y, S.m Y y) := rfl
      linarith
    have h5 : ∑ r ∈ (A.erase W).erase Y, S'.deficit r
        = ∑ r ∈ (A.erase W).erase Y, S.deficit r := by
      refine sum_congr rfl fun r hr ↦ ?_
      simp only [deficit, S', Function.update_of_ne (ne_of_mem_erase hr)]
    rw [h5]; linarith
  refine ⟨S', ⟨hmnn, h.g_nonneg, h.ρ_nonneg, h.a_nonneg, fun r ↦ ?_, fun r hr v ↦ ?_,
    fun r hr ↦ ?_, hdef.trans h.sum_deficit_le⟩, hdef, ?_, hmle, rfl, rfl, rfl⟩
  · exact (sum_le_sum fun v _ ↦ hmle r v).trans (h.mass_le r)
  · refine le_trans ?_ (h.budget r (mem_of_mem_erase hr) v)
    change S.ρ r v + _ ≤ _
    gcongr
    refine (sum_le_sum fun s _ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset W A) fun s _ _ ↦ h.nbr_nonneg r v s)
    exact sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hmle s w)
      (by linarith [free_le_one (K := K) r v s w])
  · rcases h.kind r (mem_of_mem_erase hr) with h4 | h4
    · exact .inl h4
    · exact .inr ⟨h4.ge, (sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (hmle r v) (h.ρ_nonneg r v)).trans h4.sum_le⟩
  · rw [total_density_eq hK hW hY hWY hleaf hu]
    refine total_mono (fun r v ↦ ?_) fun r v ↦ ?_
    · rw [density]
      split_ifs
      exacts [mul_nonneg (hmnn r v) (h.g_nonneg r v), hu0 v]
    · by_cases hrY : r = Y
      · subst hrY
        rw [ite_eq_left rfl, density, ite_eq_left (mem_erase.mpr ⟨hWY.symm, hY⟩)]
        simp only [S', Function.update_self, hm']
        have h4 : 0 ≤ S.m r v * S.g r v := mul_nonneg (h.m_nonneg r v) (h.g_nonneg r v)
        nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 (f v)) h4]
      · rw [ite_eq_right hrY, density, density]
        simp only [S', Function.update_of_ne hrY, le_refl]

omit [DecidableEq R] in
/-- In a forest with at least two rows, two rows have a neighbour that is the only one. -/
theorem exists_two_leaf_rows {H : SimpleGraph R} (hH : H.IsAcyclic) (hA : 2 ≤ #A) :
    ∃ W₁ ∈ A, ∃ W₂ ∈ A, W₁ ≠ W₂ ∧ (∃ Y ∈ A, W₁ ≠ Y ∧ ∀ s ∈ A, H.Adj W₁ s → s = Y) ∧
      ∃ Y ∈ A, W₂ ≠ Y ∧ ∀ s ∈ A, H.Adj W₂ s → s = Y := by
  classical
  have : Nontrivial (A : Set R) := by
    rw [Set.nontrivial_coe_sort, Finset.nontrivial_coe]
    exact one_lt_card_iff_nontrivial.mp hA
  obtain ⟨⟨W₁, h₁⟩, ⟨W₂, h₂⟩, h12, hl₁, hl₂⟩ := exists_two_leaves (hH.induce (A : Set R))
  have hne : W₁ ≠ W₂ := fun h ↦ h12 (Subtype.ext h)
  have key : ∀ W (hW : W ∈ A) Z, Z ∈ A → W ≠ Z →
      (∀ a b : (A : Set R), (H.induce (A : Set R)).Adj ⟨W, hW⟩ a →
        (H.induce (A : Set R)).Adj ⟨W, hW⟩ b → a = b) →
      ∃ Y ∈ A, W ≠ Y ∧ ∀ s ∈ A, H.Adj W s → s = Y := by
    intro W hW Z hZ hWZ hl
    by_cases h : ∃ Y ∈ A, H.Adj W Y
    · obtain ⟨Y, hY, hadj⟩ := h
      exact ⟨Y, hY, hadj.ne, fun s hs hs' ↦ congrArg Subtype.val (hl ⟨s, hs⟩ ⟨Y, hY⟩ hs' hadj)⟩
    · push Not at h
      exact ⟨Z, hZ, hWZ, fun s hs hs' ↦ absurd hs' (h s hs)⟩
  exact ⟨W₁, h₁, W₂, h₂, hne, key W₁ h₁ W₂ h₂ hne hl₁, key W₂ h₂ W₁ h₁ hne.symm hl₂⟩

/-- **Forests of rows after deletions.** The exceptions are a single row with one leaf attached, and
two plain rows. -/
theorem Valid.two_sub_le_total {H : SimpleGraph R} (hH : H.IsAcyclic)
    (hK : ∀ {r v s w}, K r v s w → K s w r v) (hKH : ∀ {r v s w}, K r v s w → H.Adj r s)
    {u : V → ℝ} (hu0 : ∀ v, 0 ≤ u v) (hu : ∑ v, u v = 1) (n : ℕ) :
    ∀ (S : Rows R V) (A : Finset R), #A = n + 1 → S.Valid K A →
      (n = 0 → ∀ r ∈ A, S.Plain r ∨ Double (S.m r) (S.g r) (S.a r)) →
      (n = 1 → ∃ r ∈ A, ¬ S.Plain r) →
      2 - ∑ r ∈ A, S.deficit r ≤ total K A (S.density A u) := by
  have hne : ∀ {r v s w}, K r v s w → r ≠ s := fun h ↦ (hKH h).ne
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp at hu
  induction n with
  | zero =>
    intro S A hA h h1 _
    obtain ⟨W, rfl⟩ := card_eq_one.mp hA
    have hW := mem_singleton_self W
    rw [sum_singleton, total_singleton hne fun r hr ↦ by
      simp only [density, mem_singleton, hr, ite_false, hu]]
    simp only [density, hW, ite_true]
    have hd := h.sum_deficit_le
    rw [sum_singleton, deficit] at hd
    rw [deficit]
    rcases h1 rfl W hW with ⟨ha, -, hg⟩ | h2
    · simp only [hg, mul_one, ha]; linarith
    · have := h2 (S.m W) (h.m_nonneg W) (fun _ ↦ le_rfl) (by linarith [h.a_nonneg W])
      linarith
  | succ n ih =>
    intro S A hA h _ h2
    obtain ⟨W₁, h₁, W₂, h₂, h12, ⟨Y₁, hY₁, hWY₁, hl₁⟩, Y₂, hY₂, hWY₂, hl₂⟩ :=
      exists_two_leaf_rows hH (A := A) (by lia)
    have hcard : ∀ W ∈ A, #(A.erase W) = n + 1 := fun W hW ↦ by
      rw [card_erase_of_mem hW, hA]; rfl
    -- A plain leaf is attached to its neighbour.
    have plain_step : ∀ W ∈ A, ∀ Y ∈ A, W ≠ Y → (∀ s ∈ A, H.Adj W s → s = Y) → S.Plain W →
        (n = 0 → ¬ S.Plain Y) → 2 - ∑ r ∈ A, S.deficit r ≤ total K A (S.density A u) := by
      intro W hW Y hY hWY hl hp hpY
      obtain ⟨S', hS', hd, ht, hload, hdouble⟩ := h.exists_attach hK hW hY hWY
        (fun s hs v w hs' ↦ hl s hs (hKH hs')) hp hu
      have hYm : Y ∈ A.erase W := mem_erase.mpr ⟨hWY.symm, hY⟩
      rw [← hd, ← ht]
      refine ih S' _ (hcard W hW) hS' (fun hn r hr ↦ ?_) fun hn ↦ ⟨Y, hYm, fun hp' ↦ ?_⟩
      · obtain rfl : r = Y := card_le_one.mp (by rw [hcard W hW, hn]) r hr Y hYm
        exact .inr (hdouble (hpY hn))
      · -- A weight loaded by a leaf is not constant `1`.
        obtain ⟨ha, hρ, hg⟩ := hp'
        have := hload.ge v₀
        rw [ha, hρ, hg] at this
        norm_num at this
    have two : n = 0 → ∀ W ∈ A, ∀ Y ∈ A, W ≠ Y → A = {W, Y} := fun hn W hW Y hY hWY ↦
      (eq_of_subset_of_card_le (insert_subset hW (singleton_subset_iff.mpr hY))
        (by rw [hA, hn, card_pair hWY])).symm
    have other : ∀ W ∈ A, ∀ Y ∈ A, W ≠ Y → S.Plain W → n = 0 → ¬ S.Plain Y := by
      intro W hW Y hY hWY hp hn hpY
      obtain ⟨r, hr, hr'⟩ := h2 (by rw [hn])
      rw [two hn W hW Y hY hWY, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [hr' hp, hr' hpY]
    by_cases hp₁ : S.Plain W₁
    · exact plain_step W₁ h₁ Y₁ hY₁ hWY₁ hl₁ hp₁ (other W₁ h₁ Y₁ hY₁ hWY₁ hp₁)
    by_cases hp₂ : S.Plain W₂
    · exact plain_step W₂ h₂ Y₂ hY₂ hWY₂ hl₂ hp₂ (other W₂ h₂ Y₂ hY₂ hWY₂ hp₂)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · -- Two rows with weights.
      have pair_step : ∀ W ∈ A, ∀ Y ∈ A, W ≠ Y → ¬ S.Plain W → ¬ S.Plain Y →
          S.deficit W ≤ S.deficit Y → 2 - ∑ r ∈ A, S.deficit r ≤ total K A (S.density A u) := by
        intro W hW Y hY hWY hpW hpY hle
        have hAWY := two hn W hW Y hY hWY
        have herase : A.erase W = {Y} := by rw [hAWY, erase_insert (by simpa using hWY)]
        have hsum : ∑ r ∈ A, S.deficit r = S.deficit W + S.deficit Y := by
          rw [hAWY, sum_pair hWY]
        have hleaf : ∀ s ∈ A, ∀ v w, K W v s w → s = Y := by
          intro s hs v w hs'
          rw [hAWY, mem_insert, mem_singleton] at hs
          exact hs.resolve_left (hne hs').symm
        rw [total_density_eq hK hW hY hWY hleaf hu, herase,
          total_singleton hne fun r hr ↦ by
            simp only [density, mem_singleton, hr, ite_false, hu], hsum]
        simp only [ite_true]
        exact Loaded.sum_pair_ge (b := 2 - ∑ v, S.m W v) (b' := 2 - ∑ v, S.m Y v)
          (k := fun w y ↦ free K W w Y y) ((h.kind W hW).resolve_left hpW)
          ((h.kind Y hY).resolve_left hpY) (h.m_nonneg W) (h.m_nonneg Y) (by ring) (by ring)
          (h.a_nonneg W) (by linarith [h.mass_le W]) (h.a_nonneg Y) (by linarith [h.mass_le Y])
          hle (h.deficit_add_le hW hY hWY) (h.ρ_nonneg Y) (fun _ _ ↦ free_nonneg _ _ _ _)
          (fun _ _ ↦ free_le_one _ _ _ _)
          (fun w ↦ by linarith [h.budget_two hW hY w, h.nbr_nonneg W w Y])
          fun y ↦ by
            have h3 : S.nbr K Y y W = ∑ w, S.m W w * (1 - free K W w Y y) :=
              sum_congr rfl fun w _ ↦ by rw [free_comm hK Y y W]
            rw [← h3]; exact h.budget_two hY hW y
      rcases le_total (S.deficit W₁) (S.deficit W₂) with hle | hle
      exacts [pair_step W₁ h₁ W₂ h₂ h12 hp₁ hp₂ hle, pair_step W₂ h₂ W₁ h₁ h12.symm hp₂ hp₁ hle]
    · -- A leaf with a weight is deleted; the other leaf still has a weight.
      obtain ⟨S', hS', hd, ht, -, hg, hρ, ha⟩ := h.exists_absorb hK h₁ hY₁ hWY₁
        (fun s hs v w hs' ↦ hl₁ s hs (hKH hs')) ((h.kind W₁ h₁).resolve_left hp₁) hu0 hu
      refine le_trans (by linarith) ((ih S' _ (hcard W₁ h₁) hS' (fun h0 ↦ absurd h0 hn.ne')
        fun _ ↦ ⟨W₂, mem_erase.mpr ⟨h12.symm, h₂⟩, ?_⟩).trans ht)
      simpa only [Plain, hg, hρ, ha] using hp₂

end Rows

end OneFreeRow
