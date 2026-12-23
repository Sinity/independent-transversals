module

public import ClearSets.ManyClear.Agree
public import ClearSets.ManyClear.Meet
import ClearSets.ManyClear.End
import ClearSets.ManyClear.Orient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Systems with the smallest mean number of clear rows

Let the mean number of clear rows be half the number of rows.

* `exists_target`: every label has load `1 / 2`, and all its conflicts are in one row, its target.
* `lt_of_pair`: if all labels of a row have the same target, then there are more sets of `m` clear
  rows than `n.choose m / 2 ^ m` in the mean, for `2 ≤ m ≤ n`.
* `exists_rings`: otherwise the system is a union of rings.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}
  {r : I → V → I}

/-- All conflicts of the label `u` of the row `i` are in the row `r i u`, and their weight is
`1 / 2`. -/
structure Target (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (r : I → V → I) : Prop where
  eq : ∀ i u, 0 < μ i u → load μ G (i, u) (r i u) = 1 / 2
  zero : ∀ i u, 0 < μ i u → ∀ l, l ≠ r i u → load μ G (i, u) l = 0

/-- The weight of the labels of the row `i` with target `k`. -/
noncomputable def towards (μ : I → V → ℝ) (r : I → V → I) (i k : I) : ℝ :=
  ∑ u, if r i u = k then μ i u else 0

omit [Fintype I] in
lemma one_sub_sum_le {c : I → ℝ} (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) (S : Finset I) :
    1 - ∑ i ∈ S, c i ≤ ∏ i ∈ S, (1 - c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 i))
    have h3 := mul_nonneg (h0 i) (sum_nonneg fun j (_ : j ∈ S) ↦ h0 j)
    linarith

/-- Numbers whose sum and product are extreme. -/
lemma exists_eq_half {c : I → ℝ} (h0 : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i ≤ 1 / 2)
    (h2 : ∏ i, (1 - c i) = 1 / 2) : ∃ k, c k = 1 / 2 ∧ ∀ l, l ≠ k → c l = 0 := by
  have h3 (i : I) : c i ≤ 1 / 2 := (single_le_sum (fun j _ ↦ h0 j) (mem_univ i)).trans h1
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h4
    push Not at h4
    norm_num [h4] at h2
  have h4 := one_sub_sum_le h0 (fun i ↦ (h3 i).trans (by norm_num)) (univ.erase k)
  have h5 : 0 ≤ ∑ i ∈ univ.erase k, c i := sum_nonneg fun i _ ↦ h0 i
  rw [← add_sum_erase _ _ (mem_univ k)] at h1
  rw [← mul_prod_erase _ _ (mem_univ k)] at h2
  have h6 := mul_le_mul_of_nonneg_left h4 (by linarith [h3 k] : 0 ≤ 1 - c k)
  have h7 : c k * ∑ i ∈ univ.erase k, c i = 0 :=
    le_antisymm (by linarith) (mul_nonneg (h0 k) h5)
  have h8 := (mul_eq_zero.mp h7).resolve_left hk
  rw [h8] at h6
  exact ⟨k, by linarith [h3 k], fun l hl ↦ (sum_eq_zero_iff_of_nonneg fun i _ ↦ h0 i).mp h8 l
    (mem_erase.mpr ⟨hl, mem_univ l⟩)⟩

/-- **Every label has one target.** -/
theorem exists_target (h : System μ G) (hX : excess μ G = 0) : ∃ r, Target μ G r := by
  have h1 (p : I × V) : 1 / 2 ≤ ∏ k, (1 - load μ G p k) := by
    refine le_trans (by linarith [h.sum_load p]) (one_sub_sum_le (load_nonneg h.law p)
      (fun k ↦ ?_) univ)
    linarith [h.sum_load p, single_le_sum (fun l _ ↦ load_nonneg (G := G) h.law p l) (mem_univ k)]
  have e (i : I) : free μ G i - 1 / 2 = ∑ u, μ i u * (∏ k, (1 - load μ G (i, u) k) - 1 / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.sum_one, one_mul]
    rfl
  have h2 (i : I) (u : V) : 0 ≤ μ i u * (∏ k, (1 - load μ G (i, u) k) - 1 / 2) :=
    mul_nonneg (h.nonneg i u) (sub_nonneg.mpr (h1 _))
  rw [excess] at hX
  simp only [e] at hX
  have h3 (i : I) (u : V) : ∃ k, 0 < μ i u →
      load μ G (i, u) k = 1 / 2 ∧ ∀ l, l ≠ k → load μ G (i, u) l = 0 := by
    by_cases hu : 0 < μ i u
    · have h4 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun u _ ↦ h2 i u).mp hX i
        (mem_univ i)
      have h5 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ h2 i u).mp h4 u (mem_univ u)
      obtain ⟨k, hk⟩ := exists_eq_half (load_nonneg h.law (i, u)) (h.sum_load _)
        (sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hu.ne'))
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨i, fun h4 ↦ absurd h4 hu⟩
  choose r hr using h3
  exact ⟨r, fun i u hu ↦ (hr i u hu).1, fun i u hu ↦ (hr i u hu).2⟩

section

variable (h : System μ G) (hr : Target μ G r)
include h hr

lemma Target.row_eq {i k : I} {u v : V} (hu : 0 < μ i u) (hv : 0 < μ k v)
    (hA : G.Adj (i, u) (k, v)) : r i u = k := by
  by_contra h1
  have h2 := hr.zero i u hu k (Ne.symm h1)
  have h3 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ by
    split_ifs; exacts [h.nonneg k v, le_rfl]).mp h2 v (mem_univ v)
  rw [ite_eq_left hA] at h3
  exact hv.ne' h3

omit hr in
lemma towards_nonneg (i k : I) : 0 ≤ towards μ r i k :=
  sum_nonneg fun u _ ↦ by split_ifs; exacts [h.nonneg i u, le_rfl]

omit hr in
lemma sum_towards (i : I) : ∑ k, towards μ r i k = 1 := by
  simp only [towards]
  rw [sum_comm, ← h.sum_one i]
  exact sum_congr rfl fun u _ ↦ by simp

omit hr in
lemma le_towards (i : I) (u : V) : μ i u ≤ towards μ r i (r i u) := by
  have h1 := single_le_sum (f := fun u' ↦ if r i u' = r i u then μ i u' else 0)
    (fun u' _ ↦ by split_ifs; exacts [h.nonneg i u', le_rfl]) (mem_univ u)
  exact (ite_eq_left (show r i u = r i u from rfl)).symm.le.trans h1

lemma Target.meet_eq (i k : I) : meet μ G i k = towards μ r i k / 2 := by
  rw [meet, towards, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  rcases (h.nonneg i u).eq_or_lt with hu | hu
  · simp [← hu]
  split_ifs with h1
  · rw [← h1, hr.eq i u hu, mul_one_div]
  · rw [hr.zero i u hu k (Ne.symm h1), mul_zero, zero_div]

lemma Target.symm (i k : I) : towards μ r i k = towards μ r k i := by
  have h1 := meet_symm (μ := μ) (G := G) i k
  rw [hr.meet_eq h, hr.meet_eq h] at h1
  linarith

lemma Target.self (i : I) : towards μ r i i = 0 := by
  have h1 : meet μ G i i = 0 := sum_eq_zero fun u _ ↦ by
    have h2 : load μ G (i, u) i = 0 :=
      sum_eq_zero fun v _ ↦ ite_eq_right fun hA ↦ h.row_ne (i, u) (i, v) hA rfl
    rw [h2, mul_zero]
  rw [hr.meet_eq h] at h1
  linarith

lemma Target.load_le (i : I) (u : V) (hu : 0 < μ i u) (k : I) (v : V) :
    (if G.Adj (i, u) (k, v) then μ k v else 0) ≤ if r k v = i then μ k v else 0 := by
  rcases (h.nonneg k v).eq_or_lt with hv | hv
  · simp [← hv]
  split_ifs with h1 h2
  exacts [le_rfl, absurd (hr.row_eq h hv hu h1.symm) h2, hv.le, le_rfl]

lemma Target.half_le {i k : I} (h1 : towards μ r i k ≠ 0) : 1 / 2 ≤ towards μ r i k := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h2 : r i u = k := by_contra fun h2 ↦ hu (ite_eq_right h2)
  rw [ite_eq_left h2] at hu
  have hu := (h.nonneg i u).lt_of_ne' hu
  rw [hr.symm h, ← hr.eq i u hu, h2]
  exact sum_le_sum fun v _ ↦ hr.load_le h i u hu k v

/-- Two halves are completely in conflict. -/
lemma Target.adj {i k : I} {u v : V} (hu : 0 < μ i u) (hv : 0 < μ k v) (h1 : r i u = k)
    (h2 : r k v = i) (h3 : towards μ r k i ≤ 1 / 2) : G.Adj (i, u) (k, v) := by
  by_contra hA
  have h4 : load μ G (i, u) k < towards μ r k i :=
    sum_lt_sum (fun v _ ↦ hr.load_le h i u hu k v)
      ⟨v, mem_univ v, by rwa [ite_eq_right hA, ite_eq_left h2]⟩
  rw [← h1, hr.eq i u hu, h1] at h4
  linarith

lemma Target.oneRow : ClearRows.Links.OneRow G (lift μ) := by
  rintro i j k ⟨i', u⟩ ⟨j', v⟩ ⟨k', v'⟩ - - hi hj hk h1 h2
  have e {i i' : I} {u : V} (h3 : lift μ i (i', u) ≠ 0) : i' = i ∧ 0 < μ i' u := by
    have h4 : i' = i := by_contra fun h4 ↦ h3 (ite_eq_right h4)
    subst h4
    rw [lift, ite_eq_left rfl] at h3
    exact ⟨rfl, (h.nonneg _ _).lt_of_ne' h3⟩
  obtain ⟨rfl, hu⟩ := e hi
  obtain ⟨rfl, hv⟩ := e hj
  obtain ⟨rfl, hv'⟩ := e hk
  exact (hr.row_eq h hu hv h1).symm.trans (hr.row_eq h hu hv' h2)

end

/-! ### Pairs of rows -/

open ClearRows.Links Polynomial in
/-- **A full pair of rows** gives more sets of clear rows. -/
theorem lt_of_pair (h : System μ G) (hr : Target μ G r) {i k : I} (hik : 1 / 2 < towards μ r i k)
    {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m < moment μ G univ m := by
  -- The two rows have no conflicts with others.
  have only {i k : I} (h1 : 1 / 2 < towards μ r i k) :
      ∀ l, l ≠ k → towards μ r i l = 0 := by
    intro l hl
    by_contra h2
    have h3 := hr.half_le h h2
    have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ {k, l})
      fun j _ _ ↦ towards_nonneg (r := r) h i j
    rw [sum_pair hl.symm, sum_towards h] at h4
    linarith
  have hki : 1 / 2 < towards μ r k i := by rwa [hr.symm h]
  have hne : i ≠ k := by
    rintro rfl
    rw [hr.self h] at hik
    norm_num at hik
  have one : towards μ r i k = 1 := by
    rw [← sum_towards (r := r) h i]
    exact (sum_eq_single_of_mem k (mem_univ k) fun l _ hl ↦ only hik l hl).symm
  have hs := ClearRows.Links.system (G := G) (P := lift μ) (fun i p ↦ by
      rw [lift]; split_ifs; exacts [h.nonneg _ _, le_rfl]) (sum_lift_eq_one h.law) (hr.oneRow h)
    fun i p _ ↦ by
      simp only [mass_lift]
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) fun j _ _ ↦
        load_nonneg h.law p j).trans (h.sum_load p)
  rw [link_lift] at hs
  have hk : k ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ k⟩
  have e1 : mu (meet μ G) univ = (a ^ 2 + b ^ 2) * mu (meet μ G) ((univ.erase i).erase k) := by
    rw [mu_end hs (mem_univ i) (mem_univ k) hne fun l _ _ hl ↦ by
        rw [hr.meet_eq h, only hik l hl, zero_div],
      mu_single (hs.mono (erase_subset i univ)) hk fun l hl _ ↦ by
        rw [hr.meet_eq h, only hki l (ne_of_mem_erase hl), zero_div], hr.meet_eq h, one]
    have hw : w ^ 2 = (a + b) ^ 2 := by rw [w]
    linear_combination -(2 * mu (meet μ G) ((univ.erase i).erase k)) * half_mul_u +
      mu (meet μ G) ((univ.erase i).erase k) * hw
  have c1 := card_erase_add_one hk
  have c2 := card_erase_add_one (mem_univ i)
  rw [card_univ] at c2
  set M := mu (meet μ G) ((univ.erase i).erase k)
  set t := #((univ.erase i).erase k)
  have ht : Fintype.card I = t + 2 := by omega
  have h1 : Nonneg (M - a ^ t) := by
    rw [← sub_add_sub_cancel M (ring t)]
    exact ((bound (t + 1)) _ _ _ (hs.mono ((erase_subset _ _).trans (erase_subset _ _)))
      (Nat.lt_succ_self _)).add (ring_sub_pow t)
  have h2 := (((nonneg_a.pow 2).add (nonneg_b.pow 2)).mul h1) m
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have e2 : (a ^ 2 + b ^ 2) * (M - a ^ t) =
      (a ^ 2 + b ^ 2) * M - a ^ (t + 2) - C (1 / 4) * (X ^ 2 * a ^ t) := by
    have h3 : b ^ 2 = C (1 / 4) * X ^ 2 := by
      rw [b, mul_pow, ← C_pow]
      norm_num
    rw [mul_sub, add_mul (a ^ 2) (b ^ 2) (a ^ t), h3]
    ring
  rw [e2, coeff_sub, coeff_sub, coeff_C_mul, coeff_X_pow_mul, coeff_a_pow, coeff_a_pow] at h2
  rw [moment_eq_coeff h.law (hr.oneRow h), e1, ht]
  have h3 : (0 : ℝ) < (t.choose j : ℝ) / 2 ^ j :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  linarith

/-! ### Rings -/

/-- **A union of rings.** -/
theorem exists_rings (h : System μ G) (hr : Target μ G r) (hw : ∀ i k, towards μ r i k ≤ 1 / 2) :
    ∃ σ A, Rings μ G σ A := by
  have half {i k : I} (h1 : towards μ r i k ≠ 0) : towards μ r i k = 1 / 2 :=
    (hw i k).antisymm (hr.half_le h h1)
  -- Every row has two neighbours.
  have other (i k : I) (hk : towards μ r i k ≠ 0) :
      ∃ l, l ≠ k ∧ towards μ r i l ≠ 0 ∧ ∀ j, j ≠ k → towards μ r i j ≠ 0 → j = l := by
    have h1 := sum_towards (r := r) h i
    rw [← add_sum_erase _ _ (mem_univ k), half hk] at h1
    obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ j ∈ univ.erase k, towards μ r i j ≠ 0 by intro h2; rw [h2] at h1; norm_num at h1)
    refine ⟨l, ne_of_mem_erase hl, hl0, fun j hjk hj ↦ by_contra fun hjl ↦ ?_⟩
    have h2 := sum_le_sum_of_subset_of_nonneg (s := {j, l}) (t := univ.erase k)
      (insert_subset (mem_erase.mpr ⟨hjk, mem_univ j⟩) (singleton_subset_iff.mpr hl))
        fun j _ _ ↦ towards_nonneg (r := r) h i j
    rw [sum_pair hjl, half hj, half hl0] at h2
    linarith
  -- A half of the row `i` is a pair `(i, k)`, where `k` is the target of its labels.
  let H := {d : I × I // towards μ r d.1 d.2 ≠ 0}
  choose o o1 o2 o3 using fun d : H ↦ other d.1.1 d.1.2 d.2
  let f (d : H) : H := ⟨(d.1.1, o d), o2 d⟩
  let t (d : H) : H := ⟨(d.1.2, d.1.1), by rw [hr.symm h]; exact d.2⟩
  have ne (d : H) : d.1.1 ≠ d.1.2 := fun h1 ↦ d.2 (by rw [← h1, hr.self h])
  obtain ⟨O, hO, hO'⟩ := exists_orientation (f := f) (t := t)
    (fun d ↦ Subtype.ext (Prod.ext rfl (o3 (f d) d.1.2 (o1 d).symm d.2).symm)) (fun d ↦ rfl)
    (fun d h1 ↦ o1 d (congrArg (fun d : H ↦ d.1.2) h1))
    fun d h1 ↦ ne d (congrArg (fun d : H ↦ d.1.2) h1)
  have start (i : I) : ∃ d ∈ O, d.1.1 = i := by
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ k, towards μ r i k ≠ 0 by rw [sum_towards h]; exact one_ne_zero)
    let d : H := ⟨(i, k), hk⟩
    by_cases h1 : d ∈ O
    exacts [⟨d, h1, rfl⟩, ⟨f d, (hO d).mpr h1, rfl⟩]
  have uniq {d d' : H} (h1 : d ∈ O) (h2 : d' ∈ O) (h3 : d.1.1 = d'.1.1) : d = d' := by
    by_contra h4
    have h5 : d'.1.2 ≠ d.1.2 := fun h5 ↦ h4 (Subtype.ext (Prod.ext h3 h5.symm))
    have h6 : d' = f d := Subtype.ext (Prod.ext h3.symm (o3 d _ h5 (by rw [h3]; exact d'.2)))
    exact (hO d).mp (h6 ▸ h2) h1
  choose D hD hDi using start
  -- The row before and the row after a row.
  let pre (i : I) : I := (D i).1.2
  let nxt (i : I) : I := o (D i)
  have pre_nxt (i : I) : pre (nxt i) = i := by
    have h1 : D (nxt i) = t (f (D i)) := uniq (hD _) (hO' _ (hD i)) (hDi _)
    change (D (nxt i)).1.2 = i
    rw [h1]
    exact hDi i
  have inj : Function.Injective nxt := Function.LeftInverse.injective pre_nxt
  let σ : Equiv.Perm I := Equiv.ofBijective nxt (Finite.injective_iff_bijective.mp inj)
  have nxt_pre (i : I) : nxt (pre i) = i := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    change nxt (pre (nxt j)) = nxt j
    rw [pre_nxt]
  have w1 (i : I) : towards μ r i (pre i) ≠ 0 := by
    have := (D i).2
    rwa [hDi] at this
  have ne' (i : I) : nxt i ≠ pre i := o1 (D i)
  have two {i k : I} (h1 : towards μ r i k ≠ 0) (h2 : k ≠ pre i) : k = nxt i :=
    o3 (D i) k h2 (by rwa [hDi])
  have pos {i : I} {u : V} (hu : 0 < μ i u) : towards μ r i (r i u) ≠ 0 :=
    (hu.trans_le (le_towards h i u)).ne'
  refine ⟨σ, fun i ↦ {u | r i u = pre i}, fun i ↦ half (w1 i), fun i u k v hu hv ↦ ?_⟩
  have hσ (i : I) : σ i = nxt i := rfl
  simp only [Set.mem_ofPred_eq, hσ]
  constructor
  · intro hA
    have h1 := hr.row_eq h hu hv hA
    have h2 := hr.row_eq h hv hu hA.symm
    by_cases h3 : k = pre i
    · have h4 : i = nxt k := by rw [h3, nxt_pre]
      refine .inr ⟨h4, fun h5 ↦ ne' k ?_, h1.trans h3⟩
      rw [← h4, ← h5, h2]
    · have h4 : k = nxt i := two (h1 ▸ pos hu) h3
      refine .inl ⟨h4, fun h5 ↦ h3 (h1.symm.trans h5), ?_⟩
      rw [h2, h4, pre_nxt]
  · have key {i k : I} {u v : V} (hu : 0 < μ i u) (hv : 0 < μ k v) (h1 : k = nxt i)
        (h2 : r i u ≠ pre i) (h3 : r k v = pre k) : G.Adj (i, u) (k, v) :=
      hr.adj h hu hv ((two (pos hu) h2).trans h1.symm) (by rw [h3, h1, pre_nxt]) (hw k i)
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    exacts [key hu hv h1 h2 h3, (key hv hu h1 h2 h3).symm]

/-- **Equality.** -/
theorem moment_eq_iff (h : System μ G) {m : ℕ} (hm : 2 ≤ m) (hn : 6000 * m ≤ Fintype.card I) :
    moment μ G univ m = (Fintype.card I).choose m / 2 ^ m ↔
      ∃ σ A, Rings μ G σ A ∧ ∀ i k, 0 < k → k ≤ m → (σ ^ k) i ≠ i := by
  constructor
  · intro h1
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hX : excess μ G = 0 := by
      have h2 := log_le h hn rfl
      rw [h1, sub_self] at h2
      by_contra h3
      have h4 := (excess_nonneg h).lt_of_ne' h3
      have h5 : (6000 * (j + 2 : ℕ) : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
      have h6 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
      refine h2.not_gt (mul_pos (mul_pos h6 (div_pos h4 (by linarith))) ?_)
      rw [mul_div_assoc', sub_pos, div_lt_one (by linarith)]
      linarith
    obtain ⟨r, hr⟩ := exists_target h hX
    have hw (i k : I) : towards μ r i k ≤ 1 / 2 := by
      by_contra h2
      exact (lt_of_pair h hr (not_le.mp h2) hm (by omega)).ne' h1
    obtain ⟨σ, A, hR⟩ := exists_rings h hr hw
    exact ⟨σ, A, hR, (hR.moment_eq_iff h.law (by omega)).mp h1⟩
  · rintro ⟨σ, A, hR, h1⟩
    exact (hR.moment_eq_iff h.law (by omega)).mpr h1

end ClearSets
