module

public import ClearRows.Certificates.Basic
public import ClearRows.Sets.Goal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The meaning of a certificate

* `eval_goalPoly`: the polynomial `goalPoly` in terms of the number of clear rows.
* `le_mean_of_certificate`: a certificate for `n` rows and sets of `m` rows that passes the check
  proves the bound for all systems of `n` rows in which all conflict loads are at most `1 / 2`.
-/

@[expose] public section

open Finset

namespace ClearRows.Sets

lemma mem_edges {n : ℕ} {e : Pair} :
    e ∈ edges n ↔ ∃ i j, i < j ∧ j < n ∧ e = (2 * i, 2 * j) := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    simp only [edges, List.mem_append, ih, List.mem_map, List.mem_range'_1]
    constructor
    · rintro (⟨i, j, h1, h2, rfl⟩ | ⟨i, h, rfl⟩)
      exacts [⟨i, j, h1, h2.trans (Nat.lt_succ_self n), rfl⟩,
        ⟨i, n, by omega, Nat.lt_succ_self n, rfl⟩]
    · rintro ⟨i, j, h1, h2, rfl⟩
      rcases (Nat.lt_succ_iff.mp h2).lt_or_eq with h | rfl
      exacts [.inl ⟨i, j, h1, h, rfl⟩, .inr ⟨i, by omega, rfl⟩]

lemma lt_of_mem_rowSets {n m : ℕ} {S : List ℕ} (h : S ∈ rowSets n m) : ∀ r ∈ S, r < n := by
  induction n generalizing m S with
  | zero => cases m <;> simp_all [rowSets]
  | succ n ih =>
    rcases m with _ | m
    · simp_all [rowSets]
    simp only [rowSets, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨S, h, rfl⟩
    · exact fun r hr ↦ (ih h r hr).trans (Nat.lt_succ_self n)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      exacts [Nat.lt_succ_self r, (ih h r hr).trans (Nat.lt_succ_self n)]

lemma length_rowSets (n m : ℕ) : (rowSets n m).length = n.choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [rowSets]
  | succ n ih => cases m <;> simp [rowSets, ih, Nat.choose_succ_succ, add_comm]

/-- The number of sets of `m` rows with the property `p`. -/
lemma sum_rowSets (p : ℕ → Prop) [DecidablePred p] (n m : ℕ) :
    ((rowSets n m).map fun S ↦ (S.map fun r ↦ if p r then (1 : ℝ) else 0).prod).sum =
      (#{r ∈ range n | p r}).choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [rowSets]
  | succ n ih =>
    rcases m with _ | m
    · simp [rowSets]
    have h : (#{r ∈ range (n + 1) | p r}).choose (m + 1) = (#{r ∈ range n | p r}).choose (m + 1) +
        if p n then (#{r ∈ range n | p r}).choose m else 0 := by
      rw [range_add_one, filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp), Nat.choose_succ_succ, add_comm]
      · rfl
    rw [h, rowSets, List.map_append, List.sum_append, ih, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.prod_cons, List.sum_map_mul_left, ih]
    split_ifs <;> simp

/-- A product of indicators. -/
lemma prod_ite {p : ℕ → Prop} [DecidablePred p] {S : List ℕ} {P : Prop} [Decidable P]
    (hP : (∀ r ∈ S, p r) ↔ P) :
    (S.map fun r ↦ if p r then (1 : ℝ) else 0).prod = if P then 1 else 0 := by
  classical
  simp only [← hP]
  clear hP
  induction S with
  | nil => simp
  | cons r S ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : p r <;> simp [h]

/-- For values `0` and `1`, a product of factors `1 - c e` is an indicator. -/
lemma prod_one_sub {c : Pair → ℝ} (h : ∀ e, c e = 0 ∨ c e = 1) {L : List Pair} {P : Prop}
    [Decidable P] (hP : (∀ e ∈ L, c e = 0) ↔ P) :
    (L.map fun e ↦ 1 - c e).prod = if P then 1 else 0 := by
  classical
  simp only [← hP]
  clear hP
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases h e with h | h <;> simp [h]

variable {n : ℕ} {V : Type*} [Fintype V]

variable [NeZero n]

/-- **The meaning of the goal.** -/
lemma eval_goalPoly (G : SimpleGraph V) [DecidableRel G.Adj] {w : Fin n → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (m : ℕ) (y : Place n → V) :
    eval (.ofGraph G w0 w1) (goalPoly n m) y =
      2 ^ m * ((clearRows G fun r ↦ y (0, r, 0)).choose m : ℝ) - n.choose m := by
  classical
  let c (p q : ℕ) : ℝ := conf G (y (place p)) (y (place q))
  have c01 (e : Pair) : c e.1 e.2 = 0 ∨ c e.1 e.2 = 1 := (RowSystem.ofGraph G w0 w1).c_eq _ _
  have symm (p q : ℕ) : c p q = c q p := conf_symm _ _
  let φ (r : ℕ) : ℝ := if ∀ s < n, c (2 * r) (2 * s) = 0 then 1 else 0
  have h1 : eval (.ofGraph G w0 w1) (goalPoly n m) y =
      ((rowSets n m).map fun S ↦ 2 ^ m * (S.map φ).prod + -1).sum := by
    rw [goalPoly, Poly.eval_flatMap]
    refine congrArg _ (List.map_congr_left fun S hS ↦ ?_)
    have h2 : eval (.ofGraph G w0 w1) (Poly.pattern [] ((edges n).filter (touches S))) y =
        (S.map φ).prod := by
      rw [Poly.eval_pattern, pairProd, List.map_nil, List.prod_nil, one_mul]
      have h3 : (∀ e ∈ (edges n).filter (touches S), c e.1 e.2 = 0) ↔
          ∀ r ∈ S, ∀ s < n, c (2 * r) (2 * s) = 0 := by
        constructor
        · intro h r hr s hs
          have hrn := lt_of_mem_rowSets hS r hr
          rcases lt_trichotomy r s with hrs | rfl | hrs
          · exact h (2 * r, 2 * s) (List.mem_filter.mpr ⟨mem_edges.mpr ⟨r, s, hrs, hs, rfl⟩,
              List.any_eq_true.mpr ⟨r, hr, by simp⟩⟩)
          · exact conf_self _
          · rw [symm]
            exact h (2 * s, 2 * r) (List.mem_filter.mpr ⟨mem_edges.mpr ⟨s, r, hrs, hrn, rfl⟩,
              List.any_eq_true.mpr ⟨r, hr, by simp⟩⟩)
        · intro h e he
          obtain ⟨he, hm⟩ := List.mem_filter.mp he
          obtain ⟨a, b, hab, hb, rfl⟩ := mem_edges.mp he
          obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hm
          have hm : a = r ∨ b = r := by simpa using hm
          rcases hm with rfl | rfl
          exacts [h a hr b hb, symm _ _ ▸ h b hr a (hab.trans hb)]
      exact (prod_one_sub c01 h3).trans (prod_ite Iff.rfl).symm
    rw [← List.singleton_append, Poly.eval_append, Poly.eval_smul, h2]
    simp [eval, pairProd, add_comm]
  have hp (r : Fin n) : (place (2 * r) : Place n) = (0, r, 0) := by
    simpa [placeNum] using place_placeNum ((0, r, 0) : Place n)
  have h4 : clearRows G (fun r ↦ y (0, r, 0)) =
      #{r ∈ range n | ∀ s < n, c (2 * r) (2 * s) = 0} := by
    rw [clearRows, card_filter, card_filter, sum_range]
    refine sum_congr rfl fun r _ ↦ ?_
    have h : (∀ j : Fin n, ¬ G.Adj (y (0, r, 0)) (y (0, j, 0))) ↔
        ∀ s < n, c (2 * r) (2 * s) = 0 := by
      refine ⟨fun h s hs ↦ ?_, fun h s ↦ ?_⟩
      · have := h ⟨s, hs⟩
        simp only [c, hp r, hp ⟨s, hs⟩, conf, this, ite_false]
      · have := h s s.2
        simpa only [c, hp, conf, ite_eq_right_iff, one_ne_zero] using this
    simp only [h]
  rw [h1, List.sum_map_add, List.sum_map_mul_left, sum_rowSets, h4, List.map_const',
    List.sum_replicate, length_rowSets, nsmul_eq_mul]
  ring

/-- **A certificate proves the bound.** -/
theorem le_mean_of_certificate {m : ℕ} {C : Certificate n} (hC : C.valid = true)
    (check : C.check (goalPoly n m) 0 = true) {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Fin n → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) :
    (n.choose m : ℝ) / 2 ^ m ≤ mean w fun x ↦ ((clearRows G x).choose m : ℝ) := by
  let S := RowSystem.ofGraph G w0 w1
  have h1 := C.mean_nonneg hC check S half
  have h2 : S.mean (eval S (goalPoly n m)) = n.factorial *
      mean w fun x ↦ 2 ^ m * ((clearRows G x).choose m : ℝ) - n.choose m := by
    rw [funext (eval_goalPoly G w0 w1 m)]
    exact S.mean_first (fun z ↦ 2 ^ m * ((clearRows G z).choose m : ℝ) - n.choose m)
      fun z π ↦ by rw [clearRows_comp]
  rw [h2, mean_sub, mean_mul_left, mean_const w1] at h1
  have h3 := nonneg_of_mul_nonneg_right h1 (by exact_mod_cast n.factorial_pos)
  rw [div_le_iff₀' (by positivity)]
  linarith

end ClearRows.Sets
