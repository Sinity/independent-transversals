module

public import ClearSets.ManyClear.Law
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The growth of the moments

* `growth`: for a conditioned law, the mean number of sets of `i + 1` clear rows is bounded below by
  that of sets of `i` clear rows. Given `i` clear rows with their labels, the other rows are
  independent, and few of them lose their chance to be clear.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}
  {R : Finset I}

omit [Fintype V] in
lemma num_eq (i : ℕ) (x : I → V) :
    num G R i x = ∑ B ∈ powersetCard i R, if B ⊆ clear G R x then 1 else 0 := by
  have e : {B ∈ powersetCard i R | B ⊆ clear G R x} = powersetCard i (clear G R x) := by
    ext B
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
  rw [sum_boole, e, card_powersetCard, num]

omit [Fintype V] in
lemma num_succ_eq (i : ℕ) (x : I → V) : (i + 1) * num G R (i + 1) x =
    ∑ B ∈ powersetCard i R, if B ⊆ clear G R x then (#(clear G R x \ B) : ℝ) else 0 := by
  have e (B : Finset I) (hB : B ∈ powersetCard i R) :
      (if B ⊆ clear G R x then (#(clear G R x \ B) : ℝ) else 0) =
        ((#(clear G R x) - i : ℕ) : ℝ) * if B ⊆ clear G R x then 1 else 0 := by
    split_ifs with h
    · rw [card_sdiff_of_subset h, (mem_powersetCard.mp hB).2, mul_one]
    · rw [mul_zero]
  rw [sum_congr rfl e, ← mul_sum, ← num_eq, num, num]
  have := Nat.choose_succ_right_eq #(clear G R x) i
  rw [mul_comm, mul_comm (((_ - _ : ℕ) : ℝ))]
  exact_mod_cast this

omit [Fintype V] in
/-- The clear rows, if the rows in `B` have the labels of `x` and the others those of `y`. -/
lemma clear_piecewise {B : Finset I} (hB : B ⊆ R) {x y : I → V}
    (hx : ∀ b ∈ B, ∀ b' ∈ B, ¬ G.Adj (b, x b) (b', x b')) :
    (B ⊆ clear G R (B.piecewise x y) ↔
      ∀ k, (k, y k) ∉ {q : I × V | q.1 ∈ R \ B ∧ ∃ b ∈ B, G.Adj (b, x b) q}) ∧
    (B ⊆ clear G R (B.piecewise x y) →
      clear G R (B.piecewise x y) \ B = clear G (R \ B) y) := by
  have inB {k : I} (hk : k ∈ B) : B.piecewise x y k = x k := piecewise_eq_of_mem B x y hk
  have offB {k : I} (hk : k ∉ B) : B.piecewise x y k = y k := piecewise_eq_of_notMem B x y hk
  constructor
  · constructor
    · rintro h k ⟨hk, b, hb, hA⟩
      have hk := mem_sdiff.mp hk
      refine (mem_clear.mp (h hb)).2 k hk.1 ?_
      rwa [inB hb, offB hk.2]
    · intro h b hb
      refine mem_clear.mpr ⟨hB hb, fun k hk hA ↦ ?_⟩
      rw [inB hb] at hA
      by_cases hkB : k ∈ B
      · rw [inB hkB] at hA
        exact hx b hb k hkB hA
      · rw [offB hkB] at hA
        exact h k ⟨mem_sdiff.mpr ⟨hk, hkB⟩, b, hb, hA⟩
  · intro h
    ext l
    simp only [mem_sdiff, mem_clear]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h3⟩, fun k hk hA ↦ h2 k hk.1 ?_⟩
      rwa [offB h3, offB hk.2]
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨h1, fun k hk hA ↦ ?_⟩, h3⟩
      by_cases hkB : k ∈ B
      · exact (mem_clear.mp (h hkB)).2 l h1 hA.symm
      · rw [offB h3, offB hkB] at hA
        exact h2 k ⟨hk, hkB⟩ hA

/-- **Growth.** -/
theorem growth (h : System μ G) {M : Set (I × V)} (hM : ∀ k, part μ M k < 1) {i : ℕ} {c : ℝ}
    (hc : ∀ S ⊆ R, #S + i = #R →
      c + 3 / 2 * (∑ k, part μ M k + i / 2) ≤ ∑ l ∈ S, prob μ G R l) :
    c * moment (cond μ M) G R i ≤ (i + 1) * moment (cond μ M) G R (i + 1) := by
  have hL := h.law
  have hC := cond_law hL hM
  rw [moment, moment, ← mean_mul_left (i + 1 : ℝ), funext (num_succ_eq (G := G) (R := R) i),
    funext (num_eq (G := G) (R := R) i), mean_sum, mean_sum, mul_sum]
  refine sum_le_sum fun B hB ↦ ?_
  obtain ⟨hB, hi⟩ := mem_powersetCard.mp hB
  rw [mean_merge hC B, mean_merge hC B fun x ↦ if B ⊆ clear G R x then
    (#(clear G R x \ B) : ℝ) else 0, ← mean_mul_left]
  refine mean_mono hC fun x _ ↦ ?_
  by_cases hx : ∀ b ∈ B, ∀ b' ∈ B, ¬ G.Adj (b, x b) (b', x b')
  swap
  · have h1 (y : I → V) : ¬ B ⊆ clear G R (B.piecewise x y) := fun h1 ↦ hx fun b hb b' hb' hA ↦ by
      refine (mem_clear.mp (h1 hb)).2 b' (hB hb') ?_
      rwa [piecewise_eq_of_mem B x y hb, piecewise_eq_of_mem B x y hb']
    simp only [h1, ite_false, mean_const hC, mul_zero, le_refl]
  -- The labels of the other rows in conflict with the labels of the rows in `B`.
  set N : Set (I × V) := {q | q.1 ∈ R \ B ∧ ∃ b ∈ B, G.Adj (b, x b) q}
  have e1 (y : I → V) : (if B ⊆ clear G R (B.piecewise x y) then (1 : ℝ) else 0) =
      avoid N y * 1 := by
    have h1 := (clear_piecewise (y := y) hB hx).1
    by_cases h2 : B ⊆ clear G R (B.piecewise x y)
    · rw [ite_eq_left h2, avoid_eq_one (h1.mp h2), mul_one]
    · rw [ite_eq_right h2, avoid_eq_zero fun h3 ↦ h2 (h1.mpr h3), zero_mul]
  have e2 (y : I → V) : (if B ⊆ clear G R (B.piecewise x y) then
      (#(clear G R (B.piecewise x y) \ B) : ℝ) else 0) =
        avoid N y * (#(clear G (R \ B) y) : ℝ) := by
    have h1 := clear_piecewise (y := y) hB hx
    by_cases h2 : B ⊆ clear G R (B.piecewise x y)
    · rw [ite_eq_left h2, avoid_eq_one (h1.1.mp h2), one_mul, h1.2 h2]
    · rw [ite_eq_right h2, avoid_eq_zero fun h3 ↦ h2 (h1.1.mpr h3), zero_mul]
  simp only [e1, e2]
  by_cases hN : ∀ k, part (cond μ M) N k < 1
  swap
  · push Not at hN
    obtain ⟨k, hk⟩ := hN
    rw [mean_avoid_eq_zero hC hk, mean_avoid_eq_zero hC hk, mul_zero]
  rw [mean_avoid hN, mean_avoid hN, mean_const (cond_law hC hN), cond_cond hL hM, mul_one,
    mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ ↦ sub_nonneg.mpr (hN k).le)
  have hU (k : I) : part μ (M ∪ N) k < 1 := by
    have h1 := cond_part (N := N) hL hM k
    have h2 := sub_pos.mpr (hN k)
    rw [h1] at h2
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (hM k))).mp h2)
  have e3 (y : I → V) : (#(clear G (R \ B) y) : ℝ) =
      ∑ l ∈ R \ B, if l ∈ clear G (R \ B) y then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr fun l hl ↦ (mem_clear.mp hl).1]
  simp only [e3]
  rw [mean_sum, sum_congr rfl fun l hl ↦ mean_clear (cond_law hL hU) h.row_ne hl]
  have h1 := sum_prob_le h hU (sdiff_subset (s := R) (t := B))
  have h2 := hc (R \ B) sdiff_subset (by
    rw [← hi]
    exact card_sdiff_add_card_eq_card hB)
  have h3 : ∑ k, part μ (M ∪ N) k ≤ ∑ k, part μ M k + i / 2 := by
    have h4 : ∑ k, part μ N k ≤ ∑ b ∈ B, ∑ k, part μ (nbr G (b, x b)) k := by
      rw [sum_comm]
      refine sum_le_sum fun k _ ↦ ?_
      simp only [part]
      rw [sum_comm]
      refine sum_le_sum fun v _ ↦ ?_
      have h5 (b : I) : 0 ≤ if (k, v) ∈ nbr G (b, x b) then μ k v else 0 := by
        split_ifs
        exacts [h.nonneg k v, le_rfl]
      by_cases hv : (k, v) ∈ N
      · rw [ite_eq_left hv]
        obtain ⟨-, b, hb, hA⟩ := hv
        exact (ite_eq_left (show (k, v) ∈ nbr G (b, x b) from hA)).ge.trans
          (single_le_sum (f := fun b ↦ if (k, v) ∈ nbr G (b, x b) then μ k v else 0)
            (fun b _ ↦ h5 b) hb)
      · rw [ite_eq_right hv]
        exact sum_nonneg fun b _ ↦ h5 b
    have h6 := sum_le_card_nsmul B _ _ fun b _ ↦ h.sum_part (b, x b)
    rw [hi, nsmul_eq_mul] at h6
    have h7 := sum_le_sum fun k (_ : k ∈ univ) ↦ part_union_le hL M N k
    rw [sum_add_distrib] at h7
    linarith
  linarith

omit [Fintype I] in
lemma cond_empty : cond μ ∅ = μ := by
  ext k v
  simp [cond, part]

/-- A row is clear with probability at least `1 / 2`. -/
lemma half_le_prob (h : System μ G) (R : Finset I) (l : I) : 1 / 2 ≤ prob μ G R l := by
  have h1 (u : V) : 1 / 2 ≤ ∏ k ∈ R, (1 - part μ (nbr G (l, u)) k) := by
    have h2 := prod_sub_prod_le (S := R) (a := fun _ ↦ 1)
      (b := fun k ↦ 1 - part μ (nbr G (l, u)) k) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) fun k ↦
        ⟨sub_nonneg.mpr (part_le_one h.law _ k), sub_le_self _ (part_nonneg h.law _ k)⟩
    simp only [prod_const_one, sub_sub_cancel, max_eq_left (part_nonneg h.law _ _)] at h2
    have h3 := (sum_le_sum_of_subset_of_nonneg (subset_univ R) fun k _ _ ↦
      part_nonneg h.law (nbr G (l, u)) k).trans (h.sum_part (l, u))
    linarith
  calc (1 / 2 : ℝ) = ∑ u, μ l u * (1 / 2) := by rw [← sum_mul, h.sum_one, one_mul]
    _ ≤ _ := sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (h1 u) (h.nonneg l u)

lemma prob_le_one (h : System μ G) (R : Finset I) (l : I) : prob μ G R l ≤ 1 := by
  rw [← h.sum_one l]
  exact sum_le_sum fun u _ ↦ mul_le_of_le_one_right (h.nonneg l u) (prod_le_one₀
    (fun k _ ↦ sub_nonneg.mpr (part_le_one h.law _ k)) fun k _ ↦
      sub_le_self _ (part_nonneg h.law _ k))

/-- Growth for a conditioned system. -/
theorem growth_cond (h : System μ G) {M : Set (I × V)} (hM : ∑ k, part μ M k ≤ 1 / 2)
    (R : Finset I) (i : ℕ) : (#R - 3 * i - 2) * moment (cond μ M) G R i ≤
      2 * (i + 1) * moment (cond μ M) G R (i + 1) := by
  have hM' (k : I) : part μ M k < 1 := by
    have := (single_le_sum (fun k _ ↦ part_nonneg h.law M k) (mem_univ k)).trans hM
    linarith
  have h1 := growth (R := R) (i := i) (c := (#R - 3 * i - 2) / 2) h hM' fun S _ hS ↦ by
    have h2 := card_nsmul_le_sum S _ _ fun l _ ↦ half_le_prob h R l
    have h3 : (#S : ℝ) + i = #R := by exact_mod_cast hS
    have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [nsmul_eq_mul] at h2
    linarith
  linarith

/-- Growth for the system itself. -/
theorem growth_univ (h : System μ G) (i : ℕ) :
    (Fintype.card I / 2 + excess μ G - 2 * i) * moment μ G univ i ≤
      (i + 1) * moment μ G univ (i + 1) := by
  have h1 := growth (R := univ) (i := i) (M := ∅)
    (c := Fintype.card I / 2 + excess μ G - 2 * i) h (by simp [part]) fun S _ hS ↦ by
      have h2 : ∑ l, prob μ G univ l = Fintype.card I / 2 + excess μ G := by
        rw [excess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        simp only [free_eq]
        ring
      have h3 := sum_add_sum_compl S (prob μ G univ)
      have h4 := sum_le_card_nsmul Sᶜ _ _ fun l _ ↦ prob_le_one h univ l
      have h5 : #Sᶜ = i := by
        rw [card_univ] at hS
        have := card_add_card_compl S
        omega
      rw [h5, nsmul_eq_mul, mul_one] at h4
      have h6 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      simp only [part, Set.mem_empty_iff_false, ite_false, sum_const_zero]
      linarith
  rwa [cond_empty] at h1

end ClearSets
