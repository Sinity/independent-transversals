module

public import ClearRows.Blocked.Model
public import ClearRows.Light.Average
import ClearRows.Blocked.Draw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two arbitrary rows without heavy pairs

The rows `o` and `o'` are arbitrary, and in all other rows each label has conflicts with one other
row only.

* `two_div_le_of_light`: the probability of no conflict, if there are no heavy pairs.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I V : Type*} [Fintype V] {G : SimpleGraph V} {P : I → V → ℝ}

variable (G) in
/-- The labels in `B` have no conflicts inside the rows `s`. -/
def Outside (P : I → V → ℝ) (B : Finset V) (s : Finset I) : Prop := ∀ i ∈ s, ∀ j ∈ s, ∀ u v,
  i ≠ j → P i u ≠ 0 → P j v ≠ 0 → u ∈ B → ¬ G.Adj u v

variable [DecidableRel G.Adj]

lemma Outside.link_unblocked [DecidableEq V] {B : Finset V} {s : Finset I} (out : Outside G P B s)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    link G (unblocked (fun _ ↦ B) P) i j = link G P i j := by
  rw [link_eq, link_eq]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hu : P i u = 0
  · simp [unblocked, hu]
  by_cases hv : P j v = 0
  · simp [unblocked, hv]
  by_cases h : G.Adj u v
  · have hu' : u ∉ B := fun h' ↦ out i hi j hj u v hij hu hv h' h
    have hv' : v ∉ B := fun h' ↦ out j hj i hi v u hij.symm hv hu h' h.symm
    simp [unblocked, hu', hv']
  · simp [conf, h]

variable [Fintype I] [DecidableEq I] {o o' : I}

variable (G P) in
/-- The number that the label `u` of the row `r` adds to the row `j`. -/
noncomputable def field (r : I) (u : V) (j : I) : ℝ := if P r u = 0 then 0 else 2 * rowLoad G P j u

variable (h0 : ∀ i v, 0 ≤ P i v) (half : Half G P)

include h0

omit [Fintype I] [DecidableEq I] in
lemma field_nonneg (r : I) (u : V) (j : I) : 0 ≤ field G P r u j := by
  unfold field
  split_ifs
  exacts [le_rfl, mul_nonneg zero_le_two (rowLoad_nonneg h0 j u)]

include half

/-- The numbers from one of the two rows. -/
lemma law {r r' : I} (h : r ≠ r') {s : Finset I} (hs : s = (univ.erase r).erase r') :
    Light.Law (P r) (fun u ↦ if P r u = 0 then 0 else 1 - 2 * rowLoad G P r' u)
      (fun j ↦ 2 * share G P j r) (field G P r) s := by
  have ne {j : I} (hj : j ∈ s) : j ≠ r := by
    rw [hs] at hj
    exact ne_of_mem_erase (mem_of_mem_erase hj)
  refine ⟨fun u j _ ↦ field_nonneg h0 r u j, fun u j _ ↦ ?_, fun u ↦ ?_, fun j hj ↦ ?_⟩
  · unfold field
    split_ifs with hu
    · exact mul_nonneg zero_le_two (share_nonneg h0 j r)
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left ?_ (h0 j v)) zero_le_two
      unfold conf
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd ⟨u, hu, h1.symm⟩ h2, zero_le_one, le_rfl]
  · unfold field
    split_ifs with hu
    · rw [sum_const_zero]
    · have h1 := half.sum_le h0 hu (notMem_erase r univ)
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ r'⟩), ← hs] at h1
      rw [← mul_sum]
      linarith
  · have h1 : ∑ u, P r u * field G P r u j = 2 * link G P r j := by
      rw [link, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      unfold field
      split_ifs with hu
      · simp [hu]
      · ring
    rw [h1, link_symm]
    exact mul_le_mul_of_nonneg_left
      (link_le_share h0 fun u hu ↦ half.rowLoad_le h0 (ne hj) hu) zero_le_two

/-- **The bound for two arbitrary rows**, without heavy pairs. -/
theorem two_div_le_of_light (h1 : ∀ i, ∑ v, P i v = 1) (h : o ≠ o')
    (one : SimpleRows G P ((univ.erase o).erase o'))
    (light : ∀ i j, i ≠ o → i ≠ o' → j ≠ o → j ≠ o' → i ≠ j →
      share G P i j ≤ 1 / 2 ∨ share G P j i ≤ 1 / 2) :
    2 / 2 ^ Fintype.card I ≤ ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  classical
  have ho' : o' ∈ univ.erase o := mem_erase.mpr ⟨h.symm, mem_univ o'⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (univ.erase o).erase o' := ⟨_, rfl⟩
  have hs' : s = (univ.erase o').erase o := hs.trans erase_right_comm
  have hc : #s + 2 = Fintype.card I := by
    have h2 := card_erase_add_one ho'
    have h3 := card_erase_add_one (mem_univ o)
    rw [← hs] at h2
    rw [card_univ] at h3
    omega
  have mem {i : I} (hi : i ∈ s) : i ≠ o ∧ i ≠ o' := by
    rw [hs] at hi
    exact ⟨ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩
  rw [← hs] at one
  -- The weights above `1` are replaced by `1`.
  have hF : Light.Frame (fun j ↦ 2 * share G P j o + 2 * share G P j o')
      (fun i j ↦ min (2 * share G P i j) 1) (fun i j ↦ 4 * link G P i j) s := by
    refine ⟨fun i j ↦ by rw [link_symm], fun i _ j _ _ ↦ le_min
      (mul_nonneg zero_le_two (share_nonneg h0 i j)) zero_le_one, fun i _ j _ _ ↦ min_le_right _ _,
        fun i _ j _ _ ↦ mul_nonneg zero_le_four (link_nonneg h0 i j), fun i hi j hj hij ↦ ?_,
          fun i hi ↦ ?_⟩
    · have h2 := link_le_mul (G := G) h0 i j
      have h3 := link_le_share h0 fun u hu ↦ half.rowLoad_le h0 hij hu
      have h4 := link_le_share h0 fun u hu ↦ half.rowLoad_le h0 hij.symm hu
      rw [link_symm] at h4
      rcases le_total (2 * share G P i j) 1 with h5 | h5 <;>
        rcases le_total (2 * share G P j i) 1 with h6 | h6
      · rw [min_eq_left h5, min_eq_left h6]
        linarith
      · rw [min_eq_left h5, min_eq_right h6]
        linarith
      · rw [min_eq_right h5, min_eq_left h6]
        linarith
      · rw [min_eq_right h5, min_eq_right h6]
        rcases light i j (mem hi).1 (mem hi).2 (mem hj).1 (mem hj).2 hij with h7 | h7 <;> linarith
    · have h2 := (sum_share_le h0 one hi).trans_eq (h1 i)
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨(mem hi).1.symm, mem_univ o⟩),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_erase.mpr ⟨(mem hi).2.symm, mem_univ o'⟩⟩),
        erase_right_comm (a := i), erase_right_comm (a := i), ← hs] at h2
      have h3 := sum_le_sum fun j (_ : j ∈ s.erase i) ↦ min_le_left (2 * share G P i j) 1
      rw [← mul_sum] at h3
      linarith
  have m1 (r r' : I) (u : V) : (if P r u = 0 then 0 else 1 - 2 * rowLoad G P r' u) ≤ 1 := by
    split_ifs
    exacts [zero_le_one, by linarith [rowLoad_nonneg (G := G) h0 r' u]]
  have avg (r r' : I) : ∑ u, P r u * (if P r u = 0 then 0 else 1 - 2 * rowLoad G P r' u) =
      1 - 2 * link G P r r' := by
    refine Eq.trans ?_ (congrArg (· - 2 * link G P r r') (h1 r))
    rw [link, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu
    · simp [hu]
    · ring
  have key := Light.half_le (M := conf G) (h0 o) (h0 o') (h1 o) (h1 o') conf_nonneg conf_le_one
    (m1 o o') (m1 o' o) (by
      rw [avg, avg, link_symm o' o, link_eq]
      linarith) hF (law h0 half h hs) (law h0 half h.symm hs')
  have e : ∑ ω : V × V, P o ω.1 * P o' ω.2 * (1 - conf G ω.1 ω.2) *
      val (fun i ↦ field G P o ω.1 i + field G P o' ω.2 i) (fun i j ↦ 4 * link G P i j) s =
        2 ^ #s * ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
    rw [sum_eq_draw_two h1 h, ← hs, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hu : P o u = 0
    · simp [hu]
    by_cases hv : P o' v = 0
    · simp [hv]
    have out : Outside G P (near G u ∪ near G v) s := fun i hi j hj y z hij hy hz hB hyz ↦ by
      rcases mem_union.mp hB with h2 | h2 <;> have h2 := (mem_filter.mp h2).2
      · exact (mem hj).1 (one i hi j o y z u hij (mem hi).1 hy hz hu hyz h2.symm)
      · exact (mem hj).2 (one i hi j o' y z v hij (mem hi).2 hy hz hv hyz h2.symm)
    have h2 : val (fun i ↦ field G P o u i + field G P o' v i) (fun i j ↦ 4 * link G P i j) s =
        2 ^ #s * mean P (ok G (fun _ ↦ near G u ∪ near G v) s) := by
      rw [two_pow_mul_mean h1 one subset_rfl]
      refine val_congr hF.symm (fun i j ↦ by rw [link_symm]) (fun i hi ↦ ?_)
        fun i hi j hj hij ↦ by rw [out.link_unblocked hi hj hij]
      rw [field, field, ite_eq_right hu, ite_eq_right hv, ← mul_add, near, near, ← filter_or,
        sum_filter, rowLoad, rowLoad, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun y _ ↦ ?_)
      by_cases hy : P i y = 0
      · simp [hy]
      by_cases h3 : G.Adj u y <;> by_cases h4 : G.Adj v y
      · exact absurd (one i hi o o' y u v (mem hi).1 (mem hi).2 hy hu hv h3.symm h4.symm) h
      all_goals simp [conf, h3, h4]
    rw [h2]
    ring
  rw [e] at key
  rw [← hc, pow_add, div_le_iff₀ (by positivity)]
  linarith

end ClearRows
