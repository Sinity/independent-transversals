module

public import ClearRows.Links.Top
public import ClearRows.Systems.Weights
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The probability of no conflict in a set of pairs

A row `i` is a probability distribution `P i` on the labels, and the conflicts are the edges of a
graph. For a set `U` of pairs of rows, `noneIn P U` is the probability that no pair in `U` is in
conflict, and `top (cut (link G P) U) univ` is the sum over the matchings in `U`.

* `top_le_noneIn`: the sum is a lower bound for the probability, if the sums are positive.
* `coeff_mu_le_mean`: the same for the coefficients of the matching polynomial.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- The numbers of the pairs in `U`. -/
def cut (p : I → I → ℝ) (U : Finset (Sym2 I)) (i j : I) : ℝ := if s(i, j) ∈ U then p i j else 0

/-- The pairs in `U` without the rows `i` and `j`. -/
def away (U : Finset (Sym2 I)) (i j : I) : Finset (Sym2 I) := {e ∈ U | i ∉ e ∧ j ∉ e}

variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ)

/-- One if no pair in `U` is in conflict, and zero otherwise. -/
def apart (U : Finset (Sym2 I)) (x : I → V) : ℝ :=
  if ∀ i j, s(i, j) ∈ U → ¬ G.Adj (x i) (x j) then 1 else 0

/-- The probability that no pair in `U` is in conflict. -/
def noneIn (U : Finset (Sym2 I)) : ℝ := mean P (apart G U)

variable {G P} {p : I → I → ℝ} {U : Finset (Sym2 I)} {i j : I}

omit [Fintype I] in
lemma cut_symm (symm : ∀ i j, p i j = p j i) (U : Finset (Sym2 I)) (i j : I) :
    cut p U i j = cut p U j i := by
  simp only [cut, Sym2.eq_swap (a := i), symm i j]

/-- One pair is added to the sum over matchings. -/
lemma top_insert (symm : ∀ i j, p i j = p j i) (hij : i ≠ j) (h : s(i, j) ∉ U) :
    top (cut p (insert s(i, j) U)) univ =
      top (cut p U) univ - p i j * top (cut p (away U i j)) univ := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have sy := cut_symm symm
  have e1 {t : Finset I} (ht : i ∉ t) : top (cut p (insert s(i, j) U)) t = top (cut p U) t :=
    top_congr (sy _) (sy _) fun k hk l hl _ ↦ by
      have hk' := ne_of_mem_of_not_mem hk ht
      have hl' := ne_of_mem_of_not_mem hl ht
      simp [cut, hk', hl']
  have e2 : top (cut p (away U i j)) univ = top (cut p U) ((univ.erase i).erase j) := by
    rw [top_erase (sy _) (mem_univ i) fun k _ ↦ by simp [cut, away],
      top_erase (sy _) hj fun k _ ↦ by simp [cut, away]]
    refine top_congr (sy _) (sy _) fun k hk l hl _ ↦ ?_
    simp only [mem_erase, mem_univ, and_true] at hk hl
    simp [cut, away, hk.1.symm, hk.2.symm, hl.1.symm, hl.2.symm]
  have e3 (k : I) (hk : k ∈ univ.erase i) : cut p (insert s(i, j) U) i k =
      cut p U i k + if k = j then p i j else 0 := by
    have hk' := ne_of_mem_erase hk
    by_cases hkj : k = j
    · subst hkj
      simp [cut, h]
    · simp [cut, hkj, hk']
  have hi : i ∉ univ.erase i := notMem_erase i _
  rw [top_eq (sy _) (mem_univ i), top_eq (sy U) (mem_univ i), e1 hi, e2, sum_congr rfl fun k hk ↦ by
    rw [e1 fun h ↦ hi (mem_of_mem_erase h), e3 k hk, add_mul, ite_mul, zero_mul], sum_add_distrib,
    sum_ite_eq' _ _ _, ite_eq_left hj]
  ring

/-- One pair is added to the pairs without conflict. -/
lemma noneIn_insert (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1) (hij : i ≠ j) :
    noneIn G P U - link G P i j * noneIn G P (away U i j) ≤ noneIn G P (insert s(i, j) U) := by
  have e : link G P i j * noneIn G P (away U i j) =
      mean P fun x ↦ conf G (x i) (x j) * apart G (away U i j) x := by
    rw [mean_mul h1 {i, j} (fun x y h ↦ by rw [h i (by simp), h j (by simp)]) fun x y h ↦ ?_,
      mean_pair h1 hij (conf G), ← link_eq]
    · rfl
    refine if_congr (forall₂_congr fun k l ↦ imp_congr_right fun hkl ↦ ?_) rfl rfl
    simp only [away, mem_filter, Sym2.mem_iff, not_or] at hkl
    rw [h k (by simp [Ne.symm hkl.2.1.1, Ne.symm hkl.2.2.1]),
      h l (by simp [Ne.symm hkl.2.1.2, Ne.symm hkl.2.2.2])]
  rw [e, noneIn, noneIn, ← mean_sub]
  refine mean_mono h0 fun x _ ↦ ?_
  have c0 (U : Finset (Sym2 I)) : 0 ≤ apart G U x := by unfold apart; split_ifs <;> norm_num
  by_cases hU : ∀ k l, s(k, l) ∈ U → ¬ G.Adj (x k) (x l)
  · have hA : apart G (away U i j) x = 1 :=
      ite_eq_left fun k l hkl ↦ hU k l (mem_of_mem_filter _ hkl)
    have hU' : apart G U x = 1 := ite_eq_left hU
    by_cases h : G.Adj (x i) (x j)
    · rw [hA, hU', conf, ite_eq_left h]
      linarith [c0 (insert s(i, j) U)]
    · have hI : apart G (insert s(i, j) U) x = 1 := ite_eq_left fun k l hkl ↦ by
        rcases mem_insert.mp hkl with hkl | hkl
        · rcases Sym2.eq_iff.mp hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h, fun h' ↦ h h'.symm]
        · exact hU k l hkl
      rw [hI, hU', conf, ite_eq_right h]
      linarith
  · have hU' : apart G U x = 0 := ite_eq_right hU
    rw [hU']
    have := mul_nonneg (conf_nonneg (G := G) (x i) (x j)) (c0 (away U i j))
    linarith [c0 (insert s(i, j) U)]

/-- **The sum over matchings is a lower bound for the probability.** -/
theorem top_le_noneIn (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (pos : ∀ U : Finset (Sym2 I), 0 < top (cut (link G P) U) univ)
    (hU : ∀ e ∈ U, ¬ e.IsDiag) : top (cut (link G P) U) univ ≤ noneIn G P U := by
  let q (U : Finset (Sym2 I)) : ℝ := noneIn G P U / top (cut (link G P) U) univ
  have key : ∀ V ⊆ U, q V ≤ q U := by
    induction U using Finset.strongInduction with
    | _ U ih =>
      intro V hV
      rcases hV.eq_or_ssubset with rfl | hV
      · exact le_rfl
      obtain ⟨e, he, heV⟩ := exists_of_ssubset hV
      have lt := erase_ssubset he
      have ih' := ih _ lt fun f hf ↦ hU f (mem_of_mem_erase hf)
      refine (ih' V fun f hf ↦ mem_erase.mpr ⟨fun h ↦ heV (h ▸ hf), hV.subset hf⟩).trans ?_
      have hne := hU e he
      have hins := insert_erase he
      have hnot := notMem_erase e U
      revert hne hins hnot ih'
      generalize U.erase e = W
      induction e using Sym2.ind with
      | _ i j =>
        intro ih' hij hins hnot
        rw [Sym2.mk_isDiag_iff] at hij
        have h2 := noneIn_insert (G := G) (U := W) h0 h1 hij
        have h3 := top_insert (p := link G P) link_symm hij hnot
        have h4 := ih' (away W i j) (filter_subset _ _)
        rw [hins] at h2 h3
        simp only [q] at h4 ⊢
        have h5 := pos W
        have h6 := pos (away W i j)
        rw [le_div_iff₀ (pos U), h3]
        rw [div_le_iff₀ h6] at h4
        have h7 := mul_le_mul_of_nonneg_left h4 (link_nonneg (G := G) h0 i j)
        have h8 : noneIn G P W / top (cut (link G P) W) univ * top (cut (link G P) W) univ =
          noneIn G P W := div_mul_cancel₀ _ h5.ne'
        rw [mul_sub, h8]
        linarith
  have h2 := key ∅ (empty_subset U)
  have e1 : noneIn G P ∅ = 1 := by
    refine Eq.trans ?_ (mean_const h1 1)
    exact congrArg _ (funext fun x ↦ by simp [apart])
  have e2 : top (cut (link G P) ∅) univ = 1 := by
    have h3 (s : Finset I) : top (cut (link G P) ∅) s = 1 := by
      induction s using Finset.induction_on with
      | empty => exact top_empty _
      | insert i s hi ih =>
        rw [top_erase (cut_symm link_symm _) (mem_insert_self i s) fun j _ ↦ by simp [cut],
          erase_insert hi, ih]
    exact h3 univ
  simp only [q, e1, e2, div_one] at h2
  rwa [le_div_iff₀ (pos U), one_mul] at h2

/-- **The matching polynomial is a lower bound** for the mean of `w ^ k`, where `k` is the number of
clear rows, in every coefficient. -/
theorem coeff_mu_le_mean (h0 : ∀ i u, 0 ≤ P i u) (h1 : ∀ i, ∑ u, P i u = 1)
    (pos : ∀ U : Finset (Sym2 I), 0 < top (cut (link G P) U) univ) (m : ℕ) :
    (mu (link G P) univ).coeff m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) := by
  -- The pairs that meet a set `S` of rows.
  let U (S : Finset I) : Finset (Sym2 I) := {e | ¬ e.IsDiag ∧ ∃ i ∈ S, i ∈ e}
  have e1 (S : Finset I) : top (meet (link G P) S) univ = top (cut (link G P) (U S)) univ :=
    top_congr (meet_symm link_symm S) (cut_symm link_symm _) fun i _ j _ hij ↦ by
      refine if_congr ?_ rfl rfl
      simp only [U, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, hij, not_false_eq_true,
        Sym2.mem_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨i, h, .inl rfl⟩) fun h ↦ ⟨j, h, .inr rfl⟩,
        fun ⟨k, hk, h⟩ ↦ h.elim (fun h ↦ .inl (h ▸ hk)) fun h ↦ .inr (h ▸ hk)⟩
  have e2 (S : Finset I) (x : I → V) : apart G (U S) x =
      if S ⊆ ({i | ∀ j, ¬ G.Adj (x i) (x j)} : Finset I) then 1 else 0 := by
    refine if_congr ⟨fun h i hi ↦ ?_, fun h i j hij hadj ↦ ?_⟩ rfl rfl
    · refine mem_filter.mpr ⟨mem_univ i, fun j hij ↦ h i j ?_ hij⟩
      have hne : i ≠ j := fun e ↦ G.loopless.irrefl _ (e ▸ hij)
      simp only [U, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact ⟨hne, i, hi, Sym2.mem_mk_left i j⟩
    · obtain ⟨-, -, k, hk, hkij⟩ := mem_filter.mp hij
      have h3 := (mem_filter.mp (h hk)).2
      rcases Sym2.mem_iff.mp hkij with rfl | rfl
      exacts [h3 j hadj, h3 i hadj.symm]
  have e3 : (mu (link G P) univ).coeff m =
      ∑ S ∈ powersetCard m univ, top (meet (link G P) S) univ := by
    rw [← sum_top link_symm, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [coeff_mul_C, coeff_X_pow, ite_mul, one_mul, zero_mul]
    exact if_congr eq_comm rfl rfl
  have e4 (x : I → V) : ((clearRows G x).choose m : ℝ) =
      ∑ S ∈ powersetCard m univ, apart G (U S) x := by
    rw [clearRows, ← card_powersetCard, sum_congr rfl fun S _ ↦ e2 S x, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
    congr 2
    ext S
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and, and_comm]
  rw [e3]
  simp only [e4]
  refine (sum_le_sum fun S _ ↦ (e1 S).trans_le (top_le_noneIn h0 h1 pos
    fun e he ↦ (mem_filter.mp he).2.1)).trans_eq ?_
  exact (mean_sum _ _).symm

end ClearRows.Links
