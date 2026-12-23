module

public import ClearRows.NearRing.Places
import Mathlib.Tactic.Ring

/-!
# Clear rows of a choice

For a choice `x` let `phi x r` be `w` if row `r` has no ring conflict, and `1` otherwise.

* `prod_factor`: the product of the factors of a set of places is the product of `phi x r` over the
  rows that belong to them.
* `loss_le`: the loss from all conflicts is at most the sum of the losses from single pairs of rows.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {n : ℕ} {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)

/-- The place to which a row belongs, for a label of the given half. -/
def place (r : ZMod n) (h : Bool) : ZMod n := if h then r - 1 else r

/-- A ring conflict between the rows `j` and `j + 1`. -/
def Conflict (x : ZMod n → V) (j : ZMod n) : Prop :=
  a j (x j) = false ∧ a (j + 1) (x (j + 1)) = true ∧ G.Adj (x j) (x (j + 1))

instance (x : ZMod n → V) : DecidablePred (Conflict G a x) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

/-- The factor of a row for its ring conflicts. -/
noncomputable def phi (x : ZMod n → V) (r : ZMod n) : ℝ[X] :=
  if Conflict G a x (place r (a r (x r))) then 1 else w

/-- The rows without any conflict. -/
def clear [NeZero n] (x : ZMod n → V) : Finset (ZMod n) := {i | ∀ j, ¬ G.Adj (x i) (x j)}

variable {G a}

lemma one_le_w : Le 1 w := one_le_T (ε := 0) le_rfl true true

lemma one_le_phi (x : ZMod n → V) (r : ZMod n) : Le 1 (phi G a x r) := by
  rw [phi]
  split_ifs
  exacts [Le.refl 1, one_le_w]

section Products

variable {I : Type*} [DecidableEq I] {φ ψ : I → ℝ[X]}

lemma one_le_prod (h : ∀ i, Le 1 (φ i)) (s : Finset I) : Le 1 (∏ i ∈ s, φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Le.refl 1
  | insert i s hi ih =>
    rw [prod_insert hi]
    simpa using Le.mul Nonneg.one Nonneg.one (h i) ih

lemma prod_le_of_subset (h : ∀ i, Le 1 (φ i)) {s u : Finset I} (hs : s ⊆ u) :
    Le (∏ i ∈ s, φ i) (∏ i ∈ u, φ i) := by
  rw [← prod_sdiff hs]
  simpa using Le.mul Nonneg.one ((one_le_prod h s).nonneg Nonneg.one)
    (one_le_prod h (u \ s)) (Le.refl _)

variable [Fintype I]

/-- The loss for a union is at most the sum of the losses. -/
lemma loss_union (h : ∀ i, Le 1 (φ i)) {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (e : κ → Finset I) :
    Le (∏ i, φ i - ∏ i ∈ (S.biUnion e)ᶜ, φ i) (∑ k ∈ S, (∏ i, φ i - ∏ i ∈ (e k)ᶜ, φ i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using Le.refl 0
  | insert k S hk ih =>
    rw [sum_insert hk, biUnion_insert]
    set U := S.biUnion e
    have h1 : ∏ i ∈ Uᶜ, φ i = (∏ i ∈ (e k ∪ U)ᶜ, φ i) * ∏ i ∈ e k \ U, φ i := by
      rw [← prod_union]
      · congr 1
        ext i
        simp only [mem_compl, mem_union, mem_sdiff]
        tauto
      · exact disjoint_left.mpr fun i hi hi' ↦ by simp_all
    have h2 : ∏ i, φ i = (∏ i ∈ (e k)ᶜ, φ i) * ∏ i ∈ e k, φ i := by
      rw [mul_comm, prod_mul_prod_compl]
    have h3 : Le (∏ i ∈ Uᶜ, φ i - ∏ i ∈ (e k ∪ U)ᶜ, φ i) (∏ i, φ i - ∏ i ∈ (e k)ᶜ, φ i) := by
      rw [h1, h2, ← mul_sub_one, ← mul_sub_one]
      refine Le.mul ((one_le_prod h _).nonneg Nonneg.one) (one_le_prod h _).sub
        (prod_le_of_subset h fun i ↦ by simp +contextual) ?_
      rw [Le, sub_sub_sub_cancel_right]
      exact (prod_le_of_subset h sdiff_subset).sub
    rw [show ∏ i, φ i - ∏ i ∈ (e k ∪ U)ᶜ, φ i = (∏ i ∈ Uᶜ, φ i - ∏ i ∈ (e k ∪ U)ᶜ, φ i) +
      (∏ i, φ i - ∏ i ∈ Uᶜ, φ i) by ring]
    exact h3.add ih

end Products

variable [NeZero n]

/-- The product over places as a product over rows. -/
lemma prod_factor (hn : 2 ≤ n) (x : ZMod n → V) (J : Finset (ZMod n)) :
    ∏ j ∈ J, factor G a j (x j) (x (j + 1)) =
      ∏ r with place r (a r (x r)) ∈ J, phi G a x r := by
  rw [← prod_fiberwise_of_maps_to (t := J) (g := fun r ↦ place r (a r (x r)))
    fun r hr ↦ (mem_filter.mp hr).2]
  refine prod_congr rfl fun j hj ↦ ?_
  have hne : j ≠ j + 1 := by
    simpa using cast_ne (n := n) (a := j.val) (b := j.val + 1) (by omega) (by omega)
  have h1 : ({r ∈ {r | place r (a r (x r)) ∈ J} | place r (a r (x r)) = j} : Finset (ZMod n)) =
      ({j, j + 1} : Finset (ZMod n)).filter fun r ↦ place r (a r (x r)) = j := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨h.2 ▸ hj, h.2⟩⟩
    have h2 := h.2
    rw [place] at h2
    split_ifs at h2
    exacts [.inr (by rw [← h2, sub_add_cancel]), .inl h2]
  have hne' : j - 1 ≠ j := fun h ↦ hne (by rw [← sub_eq_iff_eq_add]; exact h)
  rw [h1, prod_filter, prod_pair hne]
  cases hu : a j (x j) <;> cases hv : a (j + 1) (x (j + 1)) <;>
    by_cases hA : G.Adj (x j) (x (j + 1)) <;>
    simp [place, factor, phi, Conflict, T, hu, hv, hA, s_zero, hne', hne.symm, t_eq, sq]

/-- A conflict that is not a ring conflict, between labels `u` and `v` of the rows `i` and `k`. -/
def Added (G : SimpleGraph V) (a : ZMod n → V → Bool) (i k : ZMod n) (u v : V) : Prop :=
  G.Adj u v ∧ place i (a i u) ≠ place k (a k v)

instance (i k : ZMod n) (u v : V) : Decidable (Added G a i k u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableRel G.Adj] [NeZero n] in
lemma Added.symm {i k : ZMod n} {u v : V} (h : Added G a i k u v) : Added G a k i v u :=
  ⟨h.1.symm, h.2.symm⟩

omit [DecidableRel G.Adj] [NeZero n] in
/-- Two rows with a conflict that belong to the same place have a ring conflict there. -/
lemma conflict_of_place {x : ZMod n → V} {i k : ZMod n} (h : G.Adj (x i) (x k))
    (hp : place i (a i (x i)) = place k (a k (x k))) :
    Conflict G a x (place i (a i (x i))) := by
  have hne : i ≠ k := fun e ↦ G.irrefl (e ▸ h)
  cases hu : a i (x i) <;> cases hv : a k (x k) <;> simp only [place, hu, hv, Bool.false_eq_true,
    ite_true, ite_false] at hp ⊢
  · exact absurd hp hne
  · obtain rfl : k = i + 1 := by rw [hp, sub_add_cancel]
    exact ⟨hu, hv, h⟩
  · obtain rfl : i = k + 1 := by rw [← hp, sub_add_cancel]
    rw [add_sub_cancel_right]
    exact ⟨hv, hu, h.symm⟩
  · exact absurd (sub_left_injective hp) hne

/-- The pairs of rows with a conflict that is not a ring conflict. -/
def added (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool) (x : ZMod n → V) :
    Finset (ZMod n × ZMod n) :=
  {p | p.1.val < p.2.val ∧ Added G a p.1 p.2 (x p.1) (x p.2)}

/-- The loss from one pair of rows. -/
noncomputable def pairLoss (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)
    (i k : ZMod n) (x : ZMod n → V) : ℝ[X] :=
  ∏ j, factor G a j (x j) (x (j + 1)) -
    ∏ j ∈ {place i (a i (x i)), place k (a k (x k))}ᶜ, factor G a j (x j) (x (j + 1))

lemma prod_factor_univ (hn : 2 ≤ n) (x : ZMod n → V) :
    ∏ j, factor G a j (x j) (x (j + 1)) = ∏ r, phi G a x r := by
  simpa using prod_factor (G := G) (a := a) hn x univ

/-- A row without added conflicts is clear if and only if it has no ring conflict. -/
lemma phi_eq {x : ZMod n → V} {r : ZMod n} (h : ∀ k, ¬ Added G a r k (x r) (x k)) :
    phi G a x r = if r ∈ clear G x then w else 1 := by
  by_cases hc : r ∈ clear G x
  · rw [ite_eq_left hc, phi, ite_eq_right]
    intro hr
    rw [clear, mem_filter] at hc
    cases h : a r (x r) <;> rw [h, place] at hr
    · exact hc.2 _ hr.2.2
    · have := hr.2.2
      simp only [ite_true, sub_add_cancel] at this
      exact hc.2 _ this.symm
  · rw [ite_eq_right hc, phi, ite_eq_left]
    have hc' : ∃ k, G.Adj (x r) (x k) := by simpa [clear] using hc
    obtain ⟨k, hk⟩ := hc'
    by_contra hr
    exact h k ⟨hk, fun hp ↦ hr (conflict_of_place hk hp)⟩

/-- A choice without added conflicts has no loss. -/
lemma loss_eq (hn : 2 ≤ n) {x : ZMod n → V} (h : ∀ i k, ¬ Added G a i k (x i) (x k)) :
    ∏ j, factor G a j (x j) (x (j + 1)) = w ^ #(clear G x) := by
  rw [prod_factor_univ hn, prod_congr rfl fun r _ ↦ phi_eq (h r), prod_ite_mem, univ_inter,
    prod_const]

/-- **The loss of a choice.** -/
theorem loss_le (hn : 2 ≤ n) (x : ZMod n → V) :
    Le (∏ j, factor G a j (x j) (x (j + 1)) - w ^ #(clear G x))
      (∑ p ∈ added G a x, pairLoss G a p.1 p.2 x) := by
  have h0 := one_le_phi (G := G) (a := a) x
  have h1 := loss_union h0 (added G a x) fun p ↦ {p.1, p.2}
  have h2 : Le (∏ r ∈ ((added G a x).biUnion fun p ↦ {p.1, p.2})ᶜ, phi G a x r)
      (w ^ #(clear G x)) := by
    have e : w ^ #(clear G x) = ∏ r, if r ∈ clear G x then w else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [e]
    refine Le.trans (q := ∏ r ∈ ((added G a x).biUnion fun p ↦ {p.1, p.2})ᶜ,
      if r ∈ clear G x then w else 1) ?_ (prod_le_of_subset (fun r ↦ ?_) (subset_univ _))
    · refine (congrArg (Le _) (prod_congr rfl fun r hr ↦ phi_eq fun k hk ↦ ?_)).mp (Le.refl _)
      have hne : r.val ≠ k.val := fun e ↦ hk.2 (by rw [ZMod.val_injective n e])
      refine mem_compl.mp hr (mem_biUnion.mpr ?_)
      rcases hne.lt_or_gt with hlt | hlt
      · exact ⟨(r, k), by simp [added, hlt, hk], by simp⟩
      · exact ⟨(k, r), by simp [added, hlt, hk.symm], by simp⟩
    · split_ifs
      exacts [one_le_w, Le.refl 1]
  rw [prod_factor_univ hn]
  refine Le.trans (q := ∏ r, phi G a x r -
    ∏ r ∈ ((added G a x).biUnion fun p ↦ {p.1, p.2})ᶜ, phi G a x r) ?_ (h1.trans ?_)
  · rw [Le, sub_sub_sub_cancel_left]
    exact h2.sub
  · refine Le.sum fun p _ ↦ ?_
    rw [pairLoss, prod_factor_univ hn, prod_factor hn, Le, sub_sub_sub_cancel_left]
    refine (prod_le_of_subset h0 fun r hr ↦ ?_).sub
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton, not_or]
      at hr ⊢
    exact ⟨fun e ↦ hr.1 (by rw [e]), fun e ↦ hr.2 (by rw [e])⟩

end ClearRows.NearRing
