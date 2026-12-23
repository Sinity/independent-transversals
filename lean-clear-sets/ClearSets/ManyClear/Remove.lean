module

public import ClearSets.ManyClear.Row
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One conflict is removed

* `moment_sub_le`: if one conflict is removed, the mean number of sets of `m` clear rows grows by at
  most about the growth of `excess` times the mean number of sets of `m - 1` clear rows.
* `log_moment_sub_le`: the same bound for the logarithms.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G G₀ : SimpleGraph (I × V)}

/-- `G₀` has the edges of `G` and the edge from `p` to `q`. -/
structure OneMore (G₀ G : SimpleGraph (I × V)) (p q : I × V) : Prop where
  adj : ∀ u v, G₀.Adj u v ↔ G.Adj u v ∨ (u = p ∧ v = q) ∨ (u = q ∧ v = p)
  not_adj : ¬ G.Adj p q
  row_ne : p.1 ≠ q.1

lemma excess_eq (h : Law μ) (hG : ∀ p q, G.Adj p q → p.1 ≠ q.1) :
    excess μ G = mean μ (fun x ↦ (#(clear G univ x) : ℝ)) - Fintype.card I / 2 := by
  have e (x : I → V) : (#(clear G univ x) : ℝ) = ∑ l, if l ∈ clear G univ x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  simp only [e]
  rw [mean_sum, sum_congr rfl fun l _ ↦ mean_clear h hG (mem_univ l), excess, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  simp only [free_eq]
  ring

section Size

variable {m : ℕ} (hm : 3000 * m ≤ Fintype.card I) (m0 : 0 < m)
include hm m0

/-- The bounds for all systems with at most three rows less. -/
lemma small (h : System μ G) {N : Set (I × V)} (hN : ∑ k, part μ N k ≤ 1 / 2) {R : Finset I}
    (hR : Fintype.card I ≤ #R + 3) {j : ℕ} (hj : j + 1 ≤ m) :
    Small (cond μ N) G R j (2.01 * (m / Fintype.card I)) := by
  have hL := cond_law h.law (M := N) fun k ↦
    ((single_le_sum (fun k _ ↦ part_nonneg h.law N k) (mem_univ k)).trans hN).trans_lt
      (by norm_num)
  have h1 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have h2 : (Fintype.card I : ℝ) ≤ #R + 3 := by exact_mod_cast hR
  have h3 : (j + 1 : ℝ) ≤ m := by exact_mod_cast hj
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set n : ℝ := (Fintype.card I : ℝ)
  have z0 (i : ℕ) := moment_nonneg (G := G) hL R i
  -- Division by the number of rows.
  have key {a c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {s : ℝ} (h5 : c * a ≤ s * d)
      (h6 : s * n ≤ 2.01 * m * c) : a ≤ 2.01 * (m / n) * d := by
    have h7 : a ≤ s / c * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ hd)
    rw [← mul_div_assoc, div_le_div_iff₀ hc (by linarith)]
    exact h6
  refine ⟨fun p ↦ ?_, fun i hi ↦ ?_⟩
  · refine key (c := #R) (by linarith) (z0 j)
      (few_hits h hN j R (nbr G p) (by omega) (h.sum_part p)) ?_
    have h5 : (j : ℝ) * n ≤ (m - 1) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : (m : ℝ) * (n - 3) ≤ m * #R := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · subst hi
    push_cast at h3 j0
    refine key (c := #R - 2 * i - 2) (by linarith) (z0 (i + 1)) (growth_cond h hN R i) ?_
    have h5 : 2 * ((i : ℝ) + 1) * n ≤ 2 * m * n :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : m * (0.998 * n) ≤ m * ((#R : ℝ) - 2 * i - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h7 : 0 ≤ (m : ℝ) * n := mul_nonneg (by linarith) (by linarith)
    linarith

/-- One row is left out of a system without a condition. -/
lemma moment_erase_ge (h : System μ G) {R : Finset I} (hR : Fintype.card I ≤ #R + 2) {l : I}
    (hl : l ∈ R) {j : ℕ} (hj : j + 1 ≤ m) :
    (1 - 1.005 * (m / Fintype.card I)) * moment μ G (R.erase l) j ≤ moment μ G R j := by
  refine le_moment h.law hl fun v ↦ ?_
  have c1 := card_erase_add_one hl
  have h0 := few_hits_univ h j (R.erase l) (nbr G (l, v)) (by omega) (h.sum_part (l, v))
  have h1 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have h2 : (Fintype.card I : ℝ) ≤ #(R.erase l) + 3 := by exact_mod_cast (by omega)
  have h3 : (j + 1 : ℝ) ≤ m := by exact_mod_cast hj
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  set n : ℝ := (Fintype.card I : ℝ)
  have z0 := moment_nonneg (G := G) h.law (R.erase l) j
  have c0 : (0 : ℝ) < #(R.erase l) := by linarith
  have h5 : (j : ℝ) ≤ m / n * #(R.erase l) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h6 : (j : ℝ) * n ≤ (m - 1) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h7 : (m : ℝ) * (n - 3) ≤ m * #(R.erase l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine le_of_mul_le_mul_left (h0.trans ?_) c0
  have h8 := mul_le_mul_of_nonneg_right h5 z0
  linarith

/-- Two rows are left out and the others are conditioned. -/
lemma moment_pair_le (h : System μ G) {i k : I} (hik : i ≠ k) {N : Set (I × V)}
    (hN : ∑ l, part μ N l ≤ 1 / 2) (hN' : ∀ p ∈ N, p.1 ≠ i ∧ p.1 ≠ k) {j : ℕ} (hj : j + 1 ≤ m) :
    moment (cond μ N) G ((univ.erase i).erase k) j ≤
      (1 + 4.04 * (m / Fintype.card I)) * moment μ G univ j := by
  have h1 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have p1 (l : I) : part μ N l < 1 :=
    ((single_le_sum (fun k _ ↦ part_nonneg h.law N k) (mem_univ l)).trans hN).trans_lt
      (by norm_num)
  set e : ℝ := m / Fintype.card I with he
  have e0 : 0 ≤ e := by positivity
  have e1 : e ≤ 1 / 3000 := by
    rw [he, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set S := (univ.erase i).erase k with hS
  have hk : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm, mem_univ k⟩
  have c1 := card_erase_add_one (mem_univ i)
  have c2 : #S + 1 = #(univ.erase i) := card_erase_add_one hk
  rw [card_univ] at c1
  have hW : within N S = N := by
    ext p
    refine ⟨fun hp ↦ hp.2, fun hp ↦ ⟨?_, hp⟩⟩
    simp [hS, hN' p hp]
  have a1 := moment_cond_le (R := S) (j := j) (η := 2.01 * e) h.law p1 (by linarith) (by linarith)
    (fun Q _ l hl ↦ small hm m0 h ((sum_le_sum fun l _ ↦ part_mono h.law
      (fun p hp ↦ hp.2 : within N Q ⊆ N) l).trans hN)
        (by have := card_erase_add_one hl; omega) hj) subset_rfl
  have b2 := moment_erase_ge hm m0 h (by omega) hk hj
  have b3 := moment_erase_ge hm m0 h (by rw [card_univ]; omega) (mem_univ i) hj
  rw [hW] at a1
  set κ := 2 * (2.01 * e) / (1 - 2.01 * e) with hκ
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have κ1 : κ ≤ 4.023 * e := by
    rw [hκ, div_le_iff₀ (by linarith)]
    nlinarith
  have s1 : ∑ l ∈ S, part μ N l ≤ 1 / 2 := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun l _ _ ↦ part_nonneg h.law N l).trans hN
  have s2 : κ * ∑ l ∈ S, part μ N l ≤ 2.0115 * e := by
    have := mul_le_mul_of_nonneg_left s1 κ0
    linarith
  have a4 := a1 (by linarith)
  set A := moment (cond μ N) G S j
  set Y := moment μ G S j
  set Y' := moment μ G (univ.erase i) j
  set Z := moment μ G univ j
  have A0 : 0 ≤ A := moment_nonneg (cond_law h.law p1) S j
  have Z0 : 0 ≤ Z := moment_nonneg h.law univ j
  have f1 : (1 - 2.0115 * e) * A ≤ Y :=
    (mul_le_mul_of_nonneg_right (by linarith) A0).trans a4
  have t0 : 0 ≤ 1 - 1.005 * e := by linarith
  have f2 : (1 - 1.005 * e) * ((1 - 1.005 * e) * ((1 - 2.0115 * e) * A)) ≤ Z :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left f1 t0).trans b2) t0).trans b3
  have f3 : 1 ≤ (1 + 4.04 * e) * ((1 - 1.005 * e) * ((1 - 1.005 * e) * (1 - 2.0115 * e))) := by
    have g1 : 1 - 4.0215 * e ≤ (1 - 1.005 * e) * ((1 - 1.005 * e) * (1 - 2.0115 * e)) := by
      nlinarith [mul_nonneg e0 e0, mul_nonneg (mul_nonneg e0 e0) (by linarith : 0 ≤ 1 / 3000 - e)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g1 (by linarith))
    nlinarith
  calc A = 1 * A := (one_mul A).symm
    _ ≤ (1 + 4.04 * e) * ((1 - 1.005 * e) * ((1 - 1.005 * e) * (1 - 2.0115 * e))) * A :=
        mul_le_mul_of_nonneg_right f3 A0
    _ = (1 + 4.04 * e) * ((1 - 1.005 * e) * ((1 - 1.005 * e) * ((1 - 2.0115 * e) * A))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f2 (by linarith)

end Size

section Labels

variable {p q : I × V} (hp : OneMore G₀ G p q)
include hp

omit [Fintype I] [Fintype V] in
lemma OneMore.symm : OneMore G₀ G q p :=
  ⟨fun u v ↦ (hp.adj u v).trans (or_congr_right or_comm), fun h ↦ hp.not_adj h.symm,
    hp.row_ne.symm⟩

omit [Fintype V] in
/-- Other choices are not affected. -/
lemma clear_eq {x : I → V} (hx : ¬ (x p.1 = p.2 ∧ x q.1 = q.2)) :
    clear G₀ univ x = clear G univ x := by
  refine filter_congr fun i _ ↦ forall₂_congr fun k _ ↦ not_congr ?_
  rw [hp.adj, or_iff_left]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hx ⟨by rw [← h1], by rw [← h2]⟩
  · exact hx ⟨by rw [← h2], by rw [← h1]⟩

omit [Fintype V] in
/-- If the two labels are chosen, only their rows are affected. -/
lemma clear_sdiff {x : I → V} (h1 : x p.1 = p.2) (h2 : x q.1 = q.2) :
    clear G₀ univ x = ((clear G univ x).erase p.1).erase q.1 := by
  have e1 : (p.1, x p.1) = p := by rw [h1]
  have e2 : (q.1, x q.1) = q := by rw [h2]
  ext i
  simp only [mem_erase, mem_clear, mem_univ, true_and, true_implies]
  constructor
  · intro h
    refine ⟨?_, ?_, fun k hA ↦ h k ((hp.adj _ _).mpr (.inl hA))⟩
    · rintro rfl
      exact h p.1 ((hp.adj _ _).mpr (.inr (.inr ⟨e2, e1⟩)))
    · rintro rfl
      exact h q.1 ((hp.adj _ _).mpr (.inr (.inl ⟨e1, e2⟩)))
  · rintro ⟨hq, hp', h⟩ k hA
    rcases (hp.adj _ _).mp hA with hA | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h k hA
    · exact hp' (by rw [← h3])
    · exact hq (by rw [← h3])

/-- The mean of a function that is zero if the two labels are not chosen. -/
lemma mean_two (h : Law μ) {F : (I → V) → ℝ} (hF : ∀ x, ¬ (x p.1 = p.2 ∧ x q.1 = q.2) → F x = 0) :
    mean μ F = μ p.1 p.2 * μ q.1 q.2 * mean μ fun x ↦ F (update (update x p.1 p.2) q.1 q.2) := by
  rw [mean_row h q.1, sum_eq_single q.2 (fun v _ hv ↦ ?_) (by simp),
    mean_row h p.1, sum_eq_single p.2 (fun u _ hu ↦ ?_) (by simp)]
  · ring
  · rw [show (fun x : I → V ↦ F (update (update x p.1 u) q.1 q.2)) = fun _ ↦ 0 from
      funext fun x ↦ hF _ fun hx ↦ hu (by simpa [update_of_ne hp.row_ne] using hx.1),
      mean_const h, mul_zero]
  · rw [show (fun x : I → V ↦ F (update x q.1 v)) = fun _ ↦ 0 from
      funext fun x ↦ hF _ fun hx ↦ hv (by simpa using hx.2), mean_const h, mul_zero]

omit [Fintype V] in
/-- The number of clear rows if the two labels are chosen. -/
lemma card_clear {x : I → V} (h1 : x p.1 = p.2) (h2 : x q.1 = q.2) :
    #(clear G univ x) = #(clear G₀ univ x) + (if p.1 ∈ clear G univ x then 1 else 0) +
      if q.1 ∈ clear G univ x then 1 else 0 := by
  rw [clear_sdiff hp h1 h2, card_erase_eq_ite, card_erase_eq_ite]
  simp only [mem_erase, hp.row_ne.symm, ne_eq, not_false_eq_true, true_and]
  have c1 (hp' : p.1 ∈ clear G univ x) (hq : q.1 ∈ clear G univ x) : 2 ≤ #(clear G univ x) := by
    rw [← card_pair hp.row_ne]
    exact card_le_card (insert_subset hp' (singleton_subset_iff.mpr hq))
  have c2 {r : I} (hr : r ∈ clear G univ x) : 1 ≤ #(clear G univ x) := card_pos.mpr ⟨r, hr⟩
  split_ifs with h1 h2 h2
  · have := c1 h2 h1
    omega
  · have := c2 h1
    omega
  · have := c2 h2
    omega
  · omega

/-- The growth of `excess`. -/
lemma excess_sub (h : System μ G) (hG : ∀ p q, G₀.Adj p q → p.1 ≠ q.1) :
    excess μ G - excess μ G₀ = μ p.1 p.2 * μ q.1 q.2 *
      ((mean μ fun x ↦ if p.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then 1 else 0) +
        mean μ fun x ↦
          if q.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then 1 else 0) := by
  rw [excess_eq h.law h.row_ne, excess_eq h.law hG, sub_sub_sub_cancel_right, ← mean_sub,
    mean_two hp h.law fun x hx ↦ by rw [clear_eq hp hx, sub_self], ← mean_add]
  refine congrArg _ (congrArg _ (funext fun x ↦ ?_))
  rw [card_clear hp (by simp [update_of_ne hp.row_ne]) (by simp)]
  push_cast
  ring

/-- One conflict between labels of small weight changes `excess` very little. -/
lemma excess_sub_mem (h : System μ G) (h' : System μ G₀) (hw : ∀ i v, μ i v ≤ 1 / 10) :
    0 ≤ excess μ G - excess μ G₀ ∧ excess μ G - excess μ G₀ ≤ 1 / 50 := by
  have a (r : I) : 0 ≤ (mean μ fun x ↦
      if r ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then (1 : ℝ) else 0) ∧
      (mean μ fun x ↦
        if r ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then (1 : ℝ) else 0) ≤ 1 := by
    constructor
    · exact mean_nonneg h.law fun x ↦ by split_ifs <;> norm_num
    · refine (mean_mono h.law fun x _ ↦ ?_).trans_eq (mean_const h.law 1)
      split_ifs <;> norm_num
  have w0 := mul_nonneg (h.nonneg p.1 p.2) (h.nonneg q.1 q.2)
  have w1 : μ p.1 p.2 * μ q.1 q.2 ≤ 1 / 10 * (1 / 10) :=
    mul_le_mul (hw _ _) (hw _ _) (h.nonneg _ _) (by norm_num)
  rw [excess_sub hp h h'.row_ne]
  exact ⟨mul_nonneg w0 (add_nonneg (a p.1).1 (a q.1).1),
    by nlinarith [(a p.1).1, (a p.1).2, (a q.1).1, (a q.1).2]⟩

variable {m : ℕ} (hm : 3000 * m ≤ Fintype.card I) (m0 : 0 < m)
include hm m0

/-- The first of the two rows and `j` other rows. -/
lemma mean_row_clear_le (h : System μ G) {j : ℕ} (hj : j + 1 ≤ m) :
    mean μ (fun x ↦ (if p.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then 1 else 0) *
      num G ((univ.erase p.1).erase q.1) j (update (update x p.1 p.2) q.1 q.2)) ≤
    (1 + 4.04 * (m / Fintype.card I)) * moment μ G univ j *
      mean μ fun x ↦ if p.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then 1 else 0 := by
  set N : Set (I × V) := {r | (r.1 ≠ p.1 ∧ r.1 ≠ q.1) ∧ G.Adj p r}
  have hN : ∑ l, part μ N l ≤ 1 / 2 := (sum_le_sum fun l _ ↦
    part_mono h.law (show N ⊆ nbr G p from fun r hr ↦ hr.2) l).trans (h.sum_part p)
  have hN1 (l : I) : part μ N l < 1 :=
    ((single_le_sum (fun k _ ↦ part_nonneg h.law N k) (mem_univ l)).trans hN).trans_lt
      (by norm_num)
  have e1 (x : I → V) :
      (if p.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) then (1 : ℝ) else 0) =
        avoid N x := by
    have h1 : p.1 ∈ clear G univ (update (update x p.1 p.2) q.1 q.2) ↔ ∀ k, (k, x k) ∉ N := by
      simp only [mem_clear, mem_univ, true_and, true_implies, update_of_ne hp.row_ne, update_self]
      refine forall_congr' fun k ↦ not_congr ?_
      by_cases h2 : k = q.1
      · subst h2
        rw [update_self]
        exact ⟨fun h3 ↦ absurd h3 hp.not_adj, fun h3 ↦ absurd rfl h3.1.2⟩
      by_cases h3 : k = p.1
      · subst h3
        rw [update_of_ne h2, update_self]
        exact ⟨fun h4 ↦ absurd h4 (G.irrefl), fun h4 ↦ absurd rfl h4.1.1⟩
      · rw [update_of_ne h2, update_of_ne h3]
        exact ⟨fun h4 ↦ ⟨⟨h3, h2⟩, h4⟩, fun h4 ↦ h4.2⟩
    by_cases h2 : ∀ k, (k, x k) ∉ N
    · rw [ite_eq_left (h1.mpr h2), avoid_eq_one h2]
    · rw [ite_eq_right fun h3 ↦ h2 (h1.mp h3), avoid_eq_zero h2]
  have e2 (x : I → V) : num G ((univ.erase p.1).erase q.1) j
      (update (update x p.1 p.2) q.1 q.2) = num G ((univ.erase p.1).erase q.1) j x :=
    dependsOn_num fun k hk ↦ by
      have hk := mem_erase.mp (mem_coe.mp hk)
      rw [update_of_ne hk.1, update_of_ne (ne_of_mem_erase hk.2)]
  simp only [e1, e2]
  have e3 : mean μ (avoid N) = ∏ k, (1 - part μ N k) := by
    have := mean_avoid hN1 fun _ ↦ 1
    simpa only [mul_one, mean_const (cond_law h.law hN1)] using this
  rw [mean_avoid hN1, e3, mul_comm]
  exact mul_le_mul_of_nonneg_right (moment_pair_le hm m0 h hp.row_ne hN (fun r hr ↦ hr.1) hj)
    (prod_nonneg fun k _ ↦ sub_nonneg.mpr (hN1 k).le)

omit hp hm m0 in
lemma choose_add_sub_le (c a b j : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    ((c + a + b).choose (j + 2) : ℝ) - c.choose (j + 2) ≤
      (a + b) * (c.choose (j + 1) + 1 / 2 * c.choose j) := by
  have h0 : (0 : ℝ) ≤ c.choose j := Nat.cast_nonneg _
  interval_cases a <;> interval_cases b <;>
    simp only [Nat.choose_succ_succ', add_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one] <;>
    linarith

/-- **One conflict is removed.** -/
theorem moment_sub_le (h : System μ G) (hG : ∀ p q, G₀.Adj p q → p.1 ≠ q.1) {j : ℕ}
    (hj : m = j + 2) :
    moment μ G univ m - moment μ G₀ univ m ≤ (1 + 5.05 * (m / Fintype.card I)) *
      (excess μ G - excess μ G₀) * moment μ G univ (j + 1) := by
  have hL := h.law
  let up (x : I → V) : I → V := update (update x p.1 p.2) q.1 q.2
  let S := (univ.erase p.1).erase q.1
  let a (r : I) (x : I → V) : ℝ := if r ∈ clear G univ (up x) then 1 else 0
  have up1 (x : I → V) : up x p.1 = p.2 := by simp [up, update_of_ne hp.row_ne]
  have up2 (x : I → V) : up x q.1 = q.2 := by simp [up]
  have card (x : I → V) := card_clear hp (up1 x) (up2 x)
  have hZ : moment μ G univ m - moment μ G₀ univ m ≤ μ p.1 p.2 * μ q.1 q.2 *
      mean μ fun x ↦ (a p.1 x + a q.1 x) * (num G S (j + 1) (up x) + 1 / 2 * num G S j (up x)) := by
    rw [moment, moment, ← mean_sub,
      mean_two hp hL fun x hx ↦ by rw [num, num, clear_eq hp hx, sub_self]]
    refine mul_le_mul_of_nonneg_left (mean_mono hL fun x _ ↦ ?_)
      (mul_nonneg (h.nonneg _ _) (h.nonneg _ _))
    have h1 := choose_add_sub_le #(clear G₀ univ (up x))
      (if p.1 ∈ clear G univ (up x) then 1 else 0) (if q.1 ∈ clear G univ (up x) then 1 else 0) j
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [← card] at h1
    have h2 (i : ℕ) : ((#(clear G₀ univ (up x))).choose i : ℝ) ≤ num G S i (up x) := by
      refine Nat.cast_le.mpr (Nat.choose_le_choose i (card_le_card ?_))
      rw [clear_sdiff hp (up1 x) (up2 x)]
      intro l hl
      have hl1 := mem_erase.mp hl
      have hl2 := mem_erase.mp hl1.2
      refine mem_clear.mpr ⟨mem_erase.mpr ⟨hl1.1, mem_erase.mpr ⟨hl2.1, mem_univ l⟩⟩,
        fun k _ ↦ (mem_clear.mp hl2.2).2 k (mem_univ k)⟩
    subst hj
    refine h1.trans ?_
    have a0 (r : I) : 0 ≤ a r x := by
      simp only [a]
      split_ifs <;> norm_num
    have e : (((if p.1 ∈ clear G univ (up x) then 1 else 0 : ℕ) : ℝ) +
        ((if q.1 ∈ clear G univ (up x) then 1 else 0 : ℕ) : ℝ)) = a p.1 x + a q.1 x := by
      simp only [a]
      push_cast
      rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [h2 (j + 1), h2 j])
      (add_nonneg (a0 p.1) (a0 q.1))
  -- The two rows.
  set γ : ℝ := 1 + 4.04 * (m / Fintype.card I) with hγ
  have row {i : ℕ} (hi : i + 1 ≤ m) (r : I) (hr : r = p.1 ∨ r = q.1) :
      mean μ (fun x ↦ a r x * num G S i (up x)) ≤ γ * moment μ G univ i * mean μ (a r) := by
    rcases hr with rfl | rfl
    · exact mean_row_clear_le hp hm m0 h hi
    · have e1 (x : I → V) : up x = update (update x q.1 q.2) p.1 p.2 :=
        update_comm hp.row_ne _ _ _
      have e2 : S = (univ.erase q.1).erase p.1 := erase_right_comm
      simp only [a, e1, e2]
      exact mean_row_clear_le hp.symm hm m0 h hi
  have hsum : mean μ (fun x ↦ (a p.1 x + a q.1 x) *
      (num G S (j + 1) (up x) + 1 / 2 * num G S j (up x))) ≤
        γ * (moment μ G univ (j + 1) + 1 / 2 * moment μ G univ j) *
          (mean μ (a p.1) + mean μ (a q.1)) := by
    have e (x : I → V) : (a p.1 x + a q.1 x) *
        (num G S (j + 1) (up x) + 1 / 2 * num G S j (up x)) =
        (a p.1 x * num G S (j + 1) (up x) + 1 / 2 * (a p.1 x * num G S j (up x))) +
          (a q.1 x * num G S (j + 1) (up x) + 1 / 2 * (a q.1 x * num G S j (up x))) := by ring
    simp only [e]
    rw [mean_add, mean_add, mean_add, mean_mul_left, mean_mul_left]
    linarith [row (i := j + 1) (by omega) p.1 (.inl rfl), row (i := j) (by omega) p.1 (.inl rfl),
      row (i := j + 1) (by omega) q.1 (.inr rfl), row (i := j) (by omega) q.1 (.inr rfl)]
  have hsmall := (small hm m0 h (N := ∅) (by simp [part]) (R := univ) (by simp)
    (j := j + 1) (by omega)).pred_le j rfl
  rw [cond_empty] at hsmall
  have h1 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  set e : ℝ := m / Fintype.card I with he
  have e0 : 0 ≤ e := by positivity
  have e1 : e ≤ 1 / 3000 := by
    rw [he, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have Z0 := moment_nonneg (G := G) hL univ (j + 1)
  have a0 (r : I) : 0 ≤ mean μ (a r) := mean_nonneg hL fun x ↦ by
    simp only [a]
    split_ifs <;> norm_num
  have w0 := mul_nonneg (h.nonneg p.1 p.2) (h.nonneg q.1 q.2)
  have f1 : γ * (moment μ G univ (j + 1) + 1 / 2 * moment μ G univ j) ≤
      (1 + 5.05 * e) * moment μ G univ (j + 1) := by
    have f2 : γ * (moment μ G univ (j + 1) + 1 / 2 * moment μ G univ j) ≤
        γ * ((1 + 1.005 * e) * moment μ G univ (j + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hγ]; linarith)
    refine f2.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ Z0
    rw [hγ]
    nlinarith
  refine hZ.trans ?_
  rw [excess_sub hp h hG]
  have f3 := hsum.trans (mul_le_mul_of_nonneg_right f1 (add_nonneg (a0 p.1) (a0 q.1)))
  linarith [mul_le_mul_of_nonneg_left f3 w0]

/-- **One conflict is removed:** the logarithms. -/
theorem log_moment_sub_le (h : System μ G) (h' : System μ G₀) (hw : ∀ i v, μ i v ≤ 1 / 10) {j : ℕ}
    (hj : m = j + 2)
    (hZ : 0 < moment μ G₀ univ m) (hX : 0 ≤ excess μ G₀) :
    Real.log (moment μ G univ m) - Real.log (moment μ G₀ univ m) ≤
      (1 + 7.11 * (m / Fintype.card I)) * m *
        (Real.log (Fintype.card I / 2 + excess μ G) -
          Real.log (Fintype.card I / 2 + excess μ G₀)) := by
  have hsub := moment_sub_le hp hm m0 h h'.row_ne hj
  have hgrow := growth_univ h (j + 1)
  obtain ⟨δ0, δ1⟩ := excess_sub_mem hp h h' hw
  have hmono : moment μ G₀ univ m ≤ moment μ G univ m := mean_mono h.law fun x _ ↦
    Nat.cast_le.mpr (Nat.choose_le_choose m (card_le_card fun i hi ↦ mem_clear.mpr
      ⟨mem_univ i, fun k hk hA ↦ (mem_clear.mp hi).2 k hk ((hp.adj _ _).mpr (.inl hA))⟩))
  have h1 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have hj' : (m : ℝ) = j + 2 := by exact_mod_cast hj
  have Y0 := moment_nonneg (G := G) h.law univ (j + 1)
  rw [show j + 1 + 1 = m from hj.symm] at hgrow
  push_cast at hgrow
  set n : ℝ := (Fintype.card I : ℝ)
  set e : ℝ := m / n with he
  set Z := moment μ G univ m
  set Z' := moment μ G₀ univ m
  set Y := moment μ G univ (j + 1)
  set D := n / 2 + excess μ G with hD
  set D' := n / 2 + excess μ G₀ with hD'
  have n0 : 0 < n := by linarith
  have e0 : 0 ≤ e := by positivity
  have e1 : e ≤ 1 / 3000 := by
    rw [he, div_le_div_iff₀ n0 (by norm_num)]
    linarith
  have en : e * n = m := div_mul_cancel₀ _ n0.ne'
  have D0' : 0 < D' := by linarith
  have D0 : 0 < D := by linarith
  have hDn : n / 2 ≤ D := by linarith
  have hδ : excess μ G - excess μ G₀ = D - D' := by ring
  rw [hδ] at hsub δ0 δ1
  set t := (D - D') * m / D with ht
  have t0 : 0 ≤ t := by positivity
  have tD : t * D = (D - D') * m := div_mul_cancel₀ _ D0.ne'
  have t1 : t ≤ 0.04 * e := by
    rw [ht, div_le_iff₀ D0]
    have := mul_le_mul_of_nonneg_left hDn e0
    nlinarith
  -- The bound for `Z - Z'`.
  have g1 : (1 - 2 * e) * D * Y ≤ m * Z := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Y0) (hgrow.trans_eq (by rw [hj']; ring))
    have := mul_le_mul_of_nonneg_left hDn e0
    linarith
  have g2 : (1 - 2 * e) * (Z - Z') ≤ (1 + 5.05 * e) * t * Z := by
    refine le_of_mul_le_mul_right ?_ D0
    have k1 := mul_le_mul_of_nonneg_left hsub
      (mul_nonneg (by linarith : 0 ≤ 1 - 2 * e) D0.le)
    have k2 := mul_le_mul_of_nonneg_left g1
      (mul_nonneg (by linarith : 0 ≤ 1 + 5.05 * e) δ0)
    calc (1 - 2 * e) * (Z - Z') * D = (1 - 2 * e) * D * (Z - Z') := by ring
      _ ≤ _ := k1
      _ = (1 + 5.05 * e) * (D - D') * ((1 - 2 * e) * D * Y) := by ring
      _ ≤ _ := k2
      _ = (1 + 5.05 * e) * (t * D) * Z := by rw [tD]; ring
      _ = _ := by ring
  have g3 : Z / Z' - 1 ≤ (1 + 7.11 * e) * t := by
    rw [div_sub_one hZ.ne', div_le_iff₀ hZ]
    have c0 : 0 < 1 - 2 * e - (1 + 5.05 * e) * t := by nlinarith
    refine le_of_mul_le_mul_left ?_ c0
    have k1 : 1 + 5.05 * e ≤ (1 + 7.11 * e) * (1 - 2 * e - (1 + 5.05 * e) * t) := by
      have k2 : 1 - 2.05 * e ≤ 1 - 2 * e - (1 + 5.05 * e) * t := by nlinarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left k2 (by linarith))
      nlinarith [mul_nonneg e0 e0, mul_nonneg (mul_nonneg e0 e0) e0]
    have k3 := mul_le_mul_of_nonneg_right k1 (mul_nonneg t0 hZ.le)
    linarith
  have l1 : Real.log Z - Real.log Z' ≤ Z / Z' - 1 := by
    rw [← Real.log_div (hZ.trans_le hmono).ne' hZ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hZ.trans_le hmono) hZ)
  have l2 : t ≤ m * (Real.log D - Real.log D') := by
    have k1 := Real.log_le_sub_one_of_pos (div_pos D0' D0)
    rw [Real.log_div D0'.ne' D0.ne'] at k1
    have k2 : t = m * (1 - D' / D) := by
      rw [ht]
      field_simp
    rw [k2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine l1.trans (g3.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left l2 (by linarith)

end Labels

end ClearSets
