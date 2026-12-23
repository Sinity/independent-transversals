module

public import NoOverlap.System

@[expose] public section

/-!
# Heavy pairs of rows

If the conflicts between two rows have mass `μ > 1`, the count is described by a resource with two
slots of mass `√μ`. It violates the condition on resources. Such pairs of rows are disjoint, and
`merge_heavy` removes them one by one.
-/

noncomputable section
open Classical Finset
namespace NoOverlap

variable {ι κ : Type*} [Fintype κ]

/-- A system in which the resources in `H` are heavy pairs. -/
structure HeavySys (S : Finset ι) (H : Finset κ) (x : ι → κ → ℝ) (r a : ι → ℝ) (μ : κ → ℝ)
    (e₁ e₂ : κ → ι) : Prop where
  slot : ∀ i j, 0 ≤ x i j
  deficit : ∀ i, 0 ≤ a i
  private_ge : ∀ i, a i ≤ r i
  row : ∀ i ∈ S, r i + ∑ j, x i j = 2 - a i
  col : ∀ j ∉ H, ∀ i ∈ S, 0 < x i j → ∑ k ∈ S, x k j ≤ 1 + x i j
  mem₁ : ∀ j ∈ H, e₁ j ∈ S
  mem₂ : ∀ j ∈ H, e₂ j ∈ S
  ne : ∀ j ∈ H, e₁ j ≠ e₂ j
  one_lt : ∀ j ∈ H, 1 < μ j
  slot₁ : ∀ j ∈ H, x (e₁ j) j = √(μ j)
  slot₂ : ∀ j ∈ H, x (e₂ j) j = √(μ j)
  zero : ∀ j ∈ H, ∀ i ∈ S, i ≠ e₁ j → i ≠ e₂ j → x i j = 0
  private₁ : ∀ j ∈ H, μ j - √(μ j) ≤ r (e₁ j)
  private₂ : ∀ j ∈ H, μ j - √(μ j) ≤ r (e₂ j)
  deficit₁ : ∀ j ∈ H, a (e₁ j) = 0
  deficit₂ : ∀ j ∈ H, a (e₂ j) = 0
  disjoint : ∀ j ∈ H, ∀ l ∈ H, j ≠ l → e₁ j ≠ e₁ l ∧ e₁ j ≠ e₂ l ∧ e₂ j ≠ e₁ l ∧ e₂ j ≠ e₂ l

variable [Fintype ι]

theorem HeavySys.max_le_cnt {μ : κ → ℝ} {e₁ e₂ : κ → ι} (n : ℕ) : ∀ (H : Finset κ) (S : Finset ι)
    (x : ι → κ → ℝ) (r a : ι → ℝ), H.card = n → S.Nonempty → HeavySys S H x r a μ e₁ e₂ →
      max 1 (2 - ∑ i ∈ S, a i) ≤ cnt x r S univ := by
  induction n with
  | zero =>
    intro H S x r a hH hne h
    obtain rfl := card_eq_zero.mp hH
    exact Sys.max_le_cnt
      ⟨h.slot, h.deficit, h.private_ge, h.row, fun j => h.col j (notMem_empty j)⟩ hne
  | succ n ih =>
    intro H S x r a hH hne h
    obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < H.card)
    obtain ⟨i, hi⟩ : ∃ i, i = e₁ j := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = e₂ j := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = μ j := ⟨_, rfl⟩
    have hiS := h.mem₁ j hj; have hkS := h.mem₂ j hj; have hik := h.ne j hj
    have m1 := h.one_lt j hj; have ci := h.slot₁ j hj; have ck := h.slot₂ j hj
    have pi := h.private₁ j hj; have pk := h.private₂ j hj
    have ai := h.deficit₁ j hj; have ak := h.deficit₂ j hj
    have z := h.zero j hj
    rw [← hi] at hiS hik ci pi ai z
    rw [← hk] at hkS hik ck pk ak z
    rw [← hm] at m1 ci ck pi pk
    have r0 : ∀ i, 0 ≤ r i := fun i => (h.deficit i).trans (h.private_ge i)
    have hkS' : k ∈ S.erase i := mem_erase.mpr ⟨hik.symm, hkS⟩
    have sq : √m ^ 2 = m := Real.sq_sqrt (by linarith)
    have hle := merge_heavy hiS hkS hik h.slot r0 z sq ci ck pi pk
    -- the ends of the other heavy pairs
    have far : ∀ l ∈ H.erase j, l ∈ H ∧ e₁ l ≠ i ∧ e₁ l ≠ k ∧ e₂ l ≠ i ∧ e₂ l ≠ k := by
      intro l hl
      obtain ⟨hlj, hl⟩ := mem_erase.mp hl
      have := h.disjoint l hl j hj hlj
      rw [hi, hk]
      exact ⟨hl, this⟩
    have h' : HeavySys (S.erase i) (H.erase j) (Function.update x k (heavyRow x i k j))
        (Function.update r k ((r i + √m - m) + (r k + √m - m) + (m - 1)))
        (Function.update a k (m - 1)) μ e₁ e₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p l
        by_cases hp : p = k
        · subst hp; rw [Function.update_self]; exact heavyRow_nonneg h.slot _ _ _ _
        · rw [Function.update_of_ne hp]; exact h.slot p l
      · intro p
        by_cases hp : p = k
        · subst hp; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hp]; exact h.deficit p
      · intro p
        by_cases hp : p = k
        · subst hp; rw [Function.update_self, Function.update_self]; linarith
        · rw [Function.update_of_ne hp, Function.update_of_ne hp]; exact h.private_ge p
      · intro p hp
        by_cases hpk : p = k
        · subst hpk
          simp only [Function.update_self]
          rw [sum_heavyRow, ci, ck]
          have e1 := h.row i hiS
          have e2 := h.row p hkS
          rw [ai] at e1
          rw [ak] at e2
          linarith
        · simp only [Function.update_of_ne hpk]
          exact h.row p (mem_of_mem_erase hp)
      · intro l hl
        simp only [update_apply_col]
        by_cases hlj : l = j
        · subst hlj
          intro p hp hpos
          by_cases hpk : p = k
          · subst hpk
            rw [Function.update_self, heavyRow, ite_eq_left rfl] at hpos
            exact absurd hpos (lt_irrefl _)
          · rw [Function.update_of_ne hpk,
              z p (mem_of_mem_erase hp) (ne_of_mem_erase hp) hpk] at hpos
            exact absurd hpos (lt_irrefl _)
        · refine merged_col hiS hkS hik (fun p => h.slot p l)
            (h.col l fun h' => hl (mem_erase.mpr ⟨hlj, h'⟩)) ?_
          rw [heavyRow, ite_eq_right hlj]
      · exact fun l hl => mem_erase.mpr ⟨(far l hl).2.1, h.mem₁ l (far l hl).1⟩
      · exact fun l hl => mem_erase.mpr ⟨(far l hl).2.2.2.1, h.mem₂ l (far l hl).1⟩
      · exact fun l hl => h.ne l (far l hl).1
      · exact fun l hl => h.one_lt l (far l hl).1
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.1]
        exact h.slot₁ l (far l hl).1
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.2.2]
        exact h.slot₂ l (far l hl).1
      · intro l hl p hp p1 p2
        obtain ⟨hlH, f1, f2, f3, f4⟩ := far l hl
        by_cases hpk : p = k
        · subst hpk
          rw [Function.update_self, heavyRow, ite_eq_right (ne_of_mem_erase hl),
            h.zero l hlH i hiS f1.symm f3.symm, h.zero l hlH p hkS p1 p2, add_zero]
        · rw [Function.update_of_ne hpk]
          exact h.zero l hlH p (mem_of_mem_erase hp) p1 p2
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.1]
        exact h.private₁ l (far l hl).1
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.2.2]
        exact h.private₂ l (far l hl).1
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.1]
        exact h.deficit₁ l (far l hl).1
      · intro l hl
        rw [Function.update_of_ne (far l hl).2.2.2.2]
        exact h.deficit₂ l (far l hl).1
      · exact fun l hl l' hl' => h.disjoint l (far l hl).1 l' (far l' hl').1
    have IH := ih (H.erase j) (S.erase i) _ _ _ (by rw [card_erase_of_mem hj]; omega)
      ⟨k, hkS'⟩ h'
    -- the deficit grows by `m - 1`, and the count by the factor `m`
    have hD : ∑ p ∈ S.erase i, Function.update a k (m - 1) p = ∑ p ∈ S, a p + (m - 1) := by
      rw [← add_sum_erase _ _ hkS', Function.update_self, ← add_sum_erase S a hiS,
        ← add_sum_erase _ a hkS', ai, ak,
        sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _]
      ring
    rw [hD] at IH
    have D0 : 0 ≤ ∑ p ∈ S, a p := sum_nonneg fun p _ => h.deficit p
    obtain ⟨b1, b2⟩ := max_le_iff.mp IH
    refine max_le (by nlinarith) ?_
    rcases le_total (∑ p ∈ S, a p + (m - 1)) 1 with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ m),
        mul_nonneg (by linarith : 0 ≤ m - 1) (sub_nonneg.mpr hs)]
    · nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ m)]

end NoOverlap
