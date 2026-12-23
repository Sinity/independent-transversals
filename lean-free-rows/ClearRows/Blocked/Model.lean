module

public import ClearRows.Systems.Matching
public import ClearRows.Systems.Weights
import ClearRows.Blocked.Bound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rows of labels with blocked labels

A row `i` is a probability distribution `P i` on the labels, the conflicts are the edges of a graph,
and `B i` is the set of blocked labels of row `i`. In the rows `s`, each label has conflicts with
one other row only.

* `two_pow_mul_mean`: the probability that the rows `s` have no conflict and no blocked label is a
  sum over matchings.
* `field_le`: the bound for one row and for at least three rows.
-/

@[expose] public section

namespace ClearRows

open Finset Function

variable {I V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : I → Finset V)

/-- The weights `P` without the blocked labels. -/
def unblocked (P : I → V → ℝ) (i : I) (u : V) : ℝ := if u ∈ B i then 0 else P i u

/-- One if the labels are in conflict and not blocked, and zero otherwise. -/
def hit (i j : I) (u v : V) : ℝ := if (u ∉ B i ∧ v ∉ B j) ∧ G.Adj u v then 1 else 0

/-- One if the rows `t` have no conflict and no blocked label, and zero otherwise. -/
def ok (t : Finset I) (x : I → V) : ℝ :=
  if (∀ i ∈ t, x i ∉ B i) ∧ ∀ i ∈ t, ∀ j ∈ t, ¬ G.Adj (x i) (x j) then 1 else 0

variable {G B} {P : I → V → ℝ} {s : Finset I}

lemma ok_congr {t : Finset I} {x y : I → V} (h : ∀ i ∈ t, x i = y i) : ok G B t x = ok G B t y :=
  if_congr (and_congr (forall₂_congr fun k hk ↦ by rw [h k hk])
    (forall₂_congr fun k hk ↦ forall₂_congr fun l hl ↦ by rw [h k hk, h l hl])) rfl rfl

lemma unblocked_nonneg (h0 : ∀ i v, 0 ≤ P i v) (i : I) (v : V) : 0 ≤ unblocked B P i v := by
  unfold unblocked
  split_ifs
  exacts [le_rfl, h0 i v]

lemma ne_zero_of_unblocked {i : I} {v : V} (h : unblocked B P i v ≠ 0) : P i v ≠ 0 := fun h' ↦
  h (by simp [unblocked, h'])

omit [DecidableRel G.Adj] in
lemma SimpleRows.unblocked (one : SimpleRows G P s) : SimpleRows G (unblocked B P) s :=
  fun i hi j k u v v' hij hik hu hv hv' ↦ one i hi j k u v v' hij hik (ne_zero_of_unblocked hu)
    (ne_zero_of_unblocked hv) (ne_zero_of_unblocked hv')

variable [Fintype V] in
lemma sum_unblocked (i : I) :
    ∑ v, unblocked B P i v = ∑ v, P i v - ∑ v ∈ B i, P i v := by
  rw [eq_sub_iff_add_eq, ← univ_inter (B i), ← sum_ite_mem, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by unfold unblocked; split_ifs <;> ring

variable [Fintype V] in
lemma link_unblocked (i j : I) :
    link G (unblocked B P) i j = ∑ u, ∑ v, P i u * P j v * hit G B i j u v := by
  rw [link_eq]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hu : u ∈ B i <;> by_cases hv : v ∈ B j <;> simp [unblocked, hit, conf, hu, hv]

variable [Fintype V] in
lemma rowLoad_unblocked_le (h0 : ∀ i v, 0 ≤ P i v) (j : I) (u : V) :
    rowLoad G (unblocked B P) j u ≤ rowLoad G P j u := by
  refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (conf_nonneg u v)
  unfold unblocked
  split_ifs
  exacts [h0 j v, le_rfl]

variable [DecidableEq I]

/-- One row is removed. -/
lemma ok_eq (one : SimpleRows G P s) {x : I → V} (hx : ∀ i, P i (x i) ≠ 0) {t : Finset I}
    (hts : t ⊆ s) {i : I} (hi : i ∈ t) : ok G B t x = (1 - if x i ∈ B i then 1 else 0) * ok G B (t.erase i) x -
      ∑ j ∈ t.erase i, hit G B i j (x i) (x j) * ok G B ((t.erase i).erase j) x := by
  have irr {i j : I} (h : G.Adj (x i) (x j)) : i ≠ j := fun e ↦ G.loopless.irrefl _ (e ▸ h)
  have uniq {i j k : I} (hi : i ∈ t) (h1 : G.Adj (x i) (x j)) (h2 : G.Adj (x i) (x k)) : j = k :=
    one i (hts hi) j k _ _ _ (irr h1) (irr h2) (hx i) (hx j) (hx k) h1 h2
  by_cases hB : x i ∈ B i
  · rw [ite_eq_left hB, sum_eq_zero fun j _ ↦ by
      rw [hit, ite_eq_right fun h ↦ h.1.1 hB, zero_mul], ok, ite_eq_right fun h ↦ h.1 i hi hB]
    ring
  rw [ite_eq_right hB, sub_zero, one_mul]
  by_cases h : ∃ j ∈ t, G.Adj (x i) (x j)
  · obtain ⟨j, hj, hij⟩ := h
    have hj' : j ∈ t.erase i := mem_erase.mpr ⟨(irr hij).symm, hj⟩
    rw [sum_eq_single j (fun k hk hkj ↦ by
        rw [hit, ite_eq_right fun h ↦ hkj (uniq hi h.2 hij), zero_mul])
      fun h ↦ absurd hj' h, ok, ite_eq_right fun h ↦ h.2 i hi j hj hij]
    by_cases hBj : x j ∈ B j
    · rw [hit, ite_eq_right fun h ↦ h.1.2 hBj, ok, ite_eq_right fun h ↦ h.1 j hj' hBj]
      ring
    have only {k : I} (hk : k ∈ t.erase i) : ¬ G.Adj (x j) (x k) := fun h ↦
      ne_of_mem_erase hk (uniq hj h hij.symm)
    have e : ok G B (t.erase i) x = ok G B ((t.erase i).erase j) x := by
      unfold ok
      refine if_congr ⟨fun h ↦ ⟨fun k hk ↦ h.1 k (mem_of_mem_erase hk), fun k hk l hl ↦
        h.2 k (mem_of_mem_erase hk) l (mem_of_mem_erase hl)⟩, fun h ↦ ⟨fun k hk ↦ ?_,
          fun k hk l hl hkl ↦ ?_⟩⟩ rfl rfl
      · by_cases e : k = j
        · rwa [e]
        · exact h.1 k (mem_erase.mpr ⟨e, hk⟩)
      · refine h.2 k (mem_erase.mpr ⟨?_, hk⟩) l (mem_erase.mpr ⟨?_, hl⟩) hkl
        · rintro rfl
          exact only hl hkl
        · rintro rfl
          exact only hk hkl.symm
    rw [hit, ite_eq_left ⟨⟨hB, hBj⟩, hij⟩, e]
    ring
  · push Not at h
    rw [sum_eq_zero fun j hj ↦ by
      rw [hit, ite_eq_right fun h' ↦ h j (mem_of_mem_erase hj) h'.2, zero_mul], sub_zero]
    unfold ok
    refine if_congr ⟨fun h ↦ ⟨fun k hk ↦ h.1 k (mem_of_mem_erase hk), fun k hk l hl ↦
      h.2 k (mem_of_mem_erase hk) l (mem_of_mem_erase hl)⟩, fun h' ↦ ⟨fun k hk ↦ ?_,
        fun k hk l hl hkl ↦ ?_⟩⟩ rfl rfl
    · by_cases e : k = i
      · rwa [e]
      · exact h'.1 k (mem_erase.mpr ⟨e, hk⟩)
    · refine h'.2 k (mem_erase.mpr ⟨?_, hk⟩) l (mem_erase.mpr ⟨?_, hl⟩) hkl
      · rintro rfl
        exact h l hl hkl
      · rintro rfl
        exact h k hk hkl.symm

variable [Fintype I] [Fintype V]

/-- **The sum over matchings is the probability** of no conflict and no blocked label. -/
theorem two_pow_mul_mean (h1 : ∀ i, ∑ v, P i v = 1) (one : SimpleRows G P s) {t : Finset I}
    (hts : t ⊆ s) : 2 ^ #t * mean P (ok G B t) =
      val (fun i ↦ 2 * ∑ v ∈ B i, P i v) (fun i j ↦ 4 * link G (unblocked B P) i j) t := by
  induction hn : #t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hn
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [val_empty, card_empty, pow_zero, one_mul]
      exact (congrArg (mean P) (funext fun x ↦ by simp [ok])).trans (mean_const h1 1)
    have lt := card_erase_lt_of_mem hi
    have hts' := (erase_subset i t).trans hts
    have first : mean P (fun x ↦ (1 - if x i ∈ B i then 1 else 0) * ok G B (t.erase i) x) =
        (1 - ∑ v ∈ B i, P i v) * mean P (ok G B (t.erase i)) := by
      rw [mean_update h1 i, ← mean_mul_left]
      refine congrArg _ (funext fun x ↦ ?_)
      have e (v : V) : ok G B (t.erase i) (update x i v) = ok G B (t.erase i) x :=
        ok_congr fun k hk ↦ update_of_ne (ne_of_mem_erase hk) _ _
      simp only [e, update_self, ← mul_assoc, ← sum_mul, mul_sub, mul_one, sum_sub_distrib, h1,
        mul_ite, mul_zero, sum_ite_mem, univ_inter]
    have second (j : I) (hj : j ∈ t.erase i) : mean P
        (fun x ↦ hit G B i j (x i) (x j) * ok G B ((t.erase i).erase j) x) =
          link G (unblocked B P) i j * mean P (ok G B ((t.erase i).erase j)) := by
      rw [mean_mul h1 {i, j} (fun x y h ↦ by rw [h i (by simp), h j (by simp)])
        (fun x y h ↦ ok_congr fun k hk ↦ h k ?_), mean_pair h1 (ne_of_mem_erase hj).symm,
        link_unblocked]
      rw [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      exacts [notMem_erase _ _ (mem_of_mem_erase hk), notMem_erase _ _ hk]
    have e : mean P (ok G B t) = (1 - ∑ v ∈ B i, P i v) * mean P (ok G B (t.erase i)) -
        ∑ j ∈ t.erase i, link G (unblocked B P) i j * mean P (ok G B ((t.erase i).erase j)) := by
      rw [← first, ← sum_congr rfl second, ← mean_sum, ← mean_sub]
      exact mean_congr fun x hx ↦ ok_eq one hx hts hi
    rw [e, val_eq (fun i j ↦ by rw [link_symm]) hi, expand, ← ih _ lt hts' rfl, mul_sub, mul_sum,
      ← card_erase_add_one hi]
    refine congrArg₂ _ (by ring) (sum_congr rfl fun j hj ↦ ?_)
    rw [← ih _ (card_erase_le.trans_lt lt) ((erase_subset j _).trans hts') rfl,
      ← card_erase_add_one hj]
    ring

variable (h0 : ∀ i v, 0 ≤ P i v) (h1 : ∀ i, ∑ v, P i v = 1) (one : SimpleRows G P s)
  (half : Half G P)

include h0 h1 one half

/-- The weights satisfy the conditions for a system. -/
lemma system : System (fun i ↦ 2 * ∑ v ∈ B i, P i v) (fun i j ↦ 2 * share G (unblocked B P) i j)
    (fun i j ↦ 4 * link G (unblocked B P) i j) s := by
  have q0 := unblocked_nonneg (B := B) h0
  refine ⟨fun i j ↦ by rw [link_symm],
    fun i _ ↦ mul_nonneg zero_le_two (sum_nonneg fun v _ ↦ h0 i v),
    fun i _ j _ _ ↦ mul_nonneg zero_le_two (share_nonneg q0 i j),
    fun i _ j _ _ ↦ mul_nonneg zero_le_four (link_nonneg q0 i j), fun i _ j _ _ ↦ ?_,
    fun i _ j _ hij ↦ ?_, fun i hi ↦ ?_⟩
  · linarith [link_le_mul (G := G) q0 i j]
  · linarith [link_le_share (G := G) q0 (i := i) (j := j) fun u hu ↦
      (rowLoad_unblocked_le h0 j u).trans (half.rowLoad_le h0 hij (ne_zero_of_unblocked hu))]
  · have h2 := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ s))
      fun j _ _ ↦ share_nonneg (G := G) q0 i j).trans (sum_share_le q0 one.unblocked hi)
    rw [sum_unblocked, h1] at h2
    rw [← mul_sum]
    linarith

/-- **The bound for blocked labels.** -/
theorem field_le (hs : #s ≠ 0) (hs' : #s ≠ 2) :
    max 0 (2 - 2 * ∑ i ∈ s, ∑ v ∈ B i, P i v) / 2 ^ #s ≤ mean P (ok G B s) := by
  have h := system (B := B) h0 h1 one half
  rw [div_le_iff₀' (by positivity), two_pow_mul_mean h1 one subset_rfl]
  refine max_le h.val_nonneg ?_
  rw [mul_sum]
  rcases le_total (∑ i ∈ s, 2 * ∑ v ∈ B i, P i v) 2 with h2 | h2
  · exact Blocked.bound #s hs hs' _ _ _ _ h rfl h2
  · exact le_trans (by linarith) h.val_nonneg

end ClearRows
