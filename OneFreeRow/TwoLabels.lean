module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Card
import all OneFreeRow.FreeRow
import OneFreeRow.FewRows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two labels in different rows

There are at most four rows. Fix a label `x` of row `i` and delete its neighbours. Then the bound
for at most three rows gives a lower bound for the number of transversals through `x`, with the mass
of the conflicts between the rows other than `i` in the exponent. For two labels in different rows
the two exponents have a sum of at least `0`.
-/

namespace OneFreeRow

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] {d : ℕ}

/-- The mass of the conflicts between the rows `r` and `s`. -/
private noncomputable def conflictMass (d : ℕ) (K : R → V → R → V → Prop) (r s : R) : ℝ :=
  (∑ v, ({w | K r v s w}.ncard : ℝ)) / d ^ 2

/-- The conflicts between rows other than `i`. -/
private def avoid (K : R → V → R → V → Prop) (i : R) (r : R) (v : V) (s : R) (w : V) : Prop :=
  r ≠ i ∧ s ≠ i ∧ K r v s w

private theorem sum_erase_erase [DecidableEq R] {e : R → R → ℝ} (hc : ∀ r s, e r s = e s r)
    (h0 : ∀ r, e r r = 0) (i : R) :
    ∑ r ∈ univ.erase i, ∑ s ∈ univ.erase i, e r s = ∑ r, ∑ s, e r s - 2 * ∑ s, e i s := by
  have h1 : ∀ r, ∑ s ∈ univ.erase i, e r s = ∑ s, e r s - e r i := fun r ↦ by
    linarith [add_sum_erase univ (e r) (mem_univ i)]
  have h2 := add_sum_erase univ (fun r ↦ ∑ s, e r s) (mem_univ i)
  have h3 := add_sum_erase univ (fun r ↦ e r i) (mem_univ i)
  have h4 : ∑ r, e r i = ∑ s, e i s := sum_congr rfl fun r _ ↦ hc r i
  beta_reduce at h2 h3
  rw [h0] at h3
  simp only [h1, sum_sub_distrib]
  linarith

section

variable (hd : 0 < d) (hV : Fintype.card V = 2 * d) {K : R → V → R → V → Prop}
  (hK : ∀ {r v s w}, K r v s w → K s w r v) (hne : ∀ {r v s w}, K r v s w → r ≠ s)
  (hdeg : ∀ r v, {q : R × V | K r v q.1 q.2}.ncard ≤ d)

omit [Fintype R] in
include hK in
private theorem conflictMass_comm (r s : R) : conflictMass d K r s = conflictMass d K s r := by
  classical
  have h : ∀ w, {v | K s w r v} = {v | K r v s w} := fun w ↦
    Set.ext fun v ↦ ⟨fun h ↦ hK h, fun h ↦ hK h⟩
  simp only [conflictMass, h, ← sum_ite_eq_ncard]
  rw [sum_comm]

omit [Fintype R] in
include hne in
private theorem conflictMass_self (r : R) : conflictMass d K r r = 0 := by
  have h : ∀ v, {w | K r v r w} = ∅ := fun v ↦
    Set.eq_empty_of_forall_notMem fun w h ↦ hne h rfl
  simp [conflictMass, h]

include hd hV hdeg

private theorem sum_conflictMass_le (r : R) : ∑ s, conflictMass d K r s ≤ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [conflictMass]
  rw [← sum_div, div_le_iff₀ (by positivity), sum_comm]
  calc _ ≤ ∑ _v : V, (d : ℝ) := sum_le_sum fun v _ ↦ by
        rw [← Nat.cast_sum, ← ncard_prod_eq_sum fun s w ↦ K r v s w]
        exact_mod_cast hdeg r v
    _ = _ := by simp only [sum_const, card_univ, hV, nsmul_eq_mul]; push_cast; ring

include hK hne

/-- **One label.** The number of transversals through the label `x` of row `i`. -/
private theorem two_rpow_mul_pow_le_ncard [DecidableEq R] (i : R) (x : V)
    (h1 : (univ.erase i).Nonempty) (h3 : #(univ.erase i) ≤ 3) :
    (2 : ℝ) ^ ((#(univ.erase i) : ℝ) - 1
        - (∑ r ∈ univ.erase i, ∑ s ∈ univ.erase i, conflictMass d K r s) / 2)
      * (d : ℝ) ^ #(univ.erase i)
      ≤ ({z : R → V | z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard : ℝ) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨A, hA⟩ : ∃ A, A = univ.erase i := ⟨_, rfl⟩
  have memA : ∀ r, r ∈ A ↔ r ≠ i := fun r ↦ by simp [hA]
  rw [← hA] at h1 h3 ⊢
  have hdeg' : ∀ r v, {q : R × V | avoid K i r v q.1 q.2}.ncard + {y | K i y r v}.ncard ≤ d := by
    intro r v
    have hinj : Function.Injective fun y : V ↦ (i, y) := fun _ _ h ↦ congrArg Prod.snd h
    refine le_trans ?_ (hdeg r v)
    rw [← Set.ncard_image_of_injective {y | K i y r v} hinj, ← Set.ncard_union_eq]
    · refine Set.ncard_le_ncard ?_
      rintro q (h | ⟨y, hy, rfl⟩)
      exacts [h.2.2, hK hy]
    · rw [Set.disjoint_left]
      rintro _ h ⟨y, -, rfl⟩
      exact h.2.1 rfl
  have hdeg₀ : ∀ y, {q : R × V | K i y q.1 q.2}.ncard ≤ d := hdeg i
  have hvalid := valid_afterDeletion hd hV hdeg' hdeg₀ x A
  have hdef := hvalid.sum_deficit_le
  have hK' : ∀ {r v s w}, avoid K i r v s w → avoid K i s w r v := fun h ↦ ⟨h.2.1, h.1, hK h.2.2⟩
  have hne' : ∀ {r v s w}, avoid K i r v s w → r ≠ s := fun h ↦ hne h.2.2
  have hlink : ∑ r ∈ A, ∑ s ∈ A, (afterDeletion d (K i) x).link (avoid K i) r s
      ≤ ∑ r ∈ A, ∑ s ∈ A, conflictMass d K r s := by
    refine sum_le_sum fun r hr ↦ sum_le_sum fun s hs ↦
      (link_le hd hV hdeg' hdeg₀ x r s).trans_eq ?_
    have h : ∀ v, {w | avoid K i r v s w} = {w | K r v s w} := fun v ↦
      Set.ext fun w ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨(memA r).mp hr, (memA s).mp hs, h⟩⟩
    simp only [conflictMass, h]
  -- The removed row `i` keeps the law that is concentrated at `x`.
  let u : V → ℝ := fun v ↦ if v = x then 1 else 0
  have hu0 : ∀ v, 0 ≤ u v := fun v ↦ by simp only [u]; split_ifs <;> norm_num
  have hu : ∑ v, u v = 1 := by simp [u]
  have htotal : total (avoid K i) A ((afterDeletion d (K i) x).density A u) = (1 / (d : ℝ)) ^ #A
      * ({z : R → V | z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard : ℝ) := by
    rw [← sum_ite_eq_ncard _ (inst := Classical.decPred _), mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    have hprod : ∏ r, (afterDeletion d (K i) x).density A u r (z r)
        = u (z i) * ∏ r ∈ A, if K i x r (z r) then 0 else 1 / (d : ℝ) := by
      rw [← mul_prod_erase univ _ (mem_univ i), ← hA]
      refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun r hr ↦ ?_)
      · rw [Rows.density, ite_eq_right fun h ↦ (memA i).mp h rfl]
      · simp only [Rows.density, hr, ite_true, afterDeletion, mul_one]
    rw [hprod]
    by_cases hz : z i = x
    · have hiff : (∀ r ∈ A, ∀ s ∈ A, ¬ avoid K i r (z r) s (z s)) ∧ (∀ r ∈ A, ¬ K i x r (z r)) ↔
          ∀ r s, ¬ K r (z r) s (z s) := by
        constructor
        · rintro ⟨h1, h2⟩ r s h
          by_cases hr : r = i
          · rw [hr, hz] at h
            exact h2 s ((memA s).mpr (hne h).symm) h
          by_cases hs : s = i
          · rw [hs, hz] at h
            exact h2 r ((memA r).mpr hr) (hK h)
          · exact h1 r ((memA r).mpr hr) s ((memA s).mpr hs) ⟨hr, hs, h⟩
        · exact fun h ↦ ⟨fun r _ s _ h' ↦ h r s h'.2.2, fun r _ h' ↦ h i r (by rwa [hz])⟩
      have hu1 : u (z i) = 1 := ite_eq_left hz
      by_cases h2 : ∀ r ∈ A, ¬ K i x r (z r)
      · have hP : (∀ r ∈ A, ∀ s ∈ A, ¬ avoid K i r (z r) s (z s)) ↔
            z i = x ∧ ∀ r s, ¬ K r (z r) s (z s) :=
          ⟨fun h ↦ ⟨hz, hiff.mp ⟨h, h2⟩⟩, fun h ↦ (hiff.mpr h.2).1⟩
        rw [hu1, one_mul, prod_congr rfl fun r hr ↦ ite_eq_right (h2 r hr), prod_const]
        by_cases h : ∀ r ∈ A, ∀ s ∈ A, ¬ avoid K i r (z r) s (z s)
        · rw [ite_eq_left h, ite_eq_left (hP.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hP.mpr h)]
      · have h0 : ∏ r ∈ A, (if K i x r (z r) then 0 else 1 / (d : ℝ)) = 0 := by
          push Not at h2
          obtain ⟨r, hr, h⟩ := h2
          exact prod_eq_zero hr (ite_eq_left h)
        have h : ¬ (z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)) := fun h ↦ h2 (hiff.mpr h.2).2
        rw [h0, mul_zero, zero_mul, ite_eq_right h, mul_zero]
    · have hu1 : u (z i) = 0 := ite_eq_right hz
      have h : ¬ (z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)) := fun h ↦ hz h.1
      rw [hu1, zero_mul, zero_mul, ite_eq_right h, mul_zero]
  have hbound : (2 : ℝ) ^ ((#A : ℝ) - 1 - (∑ r ∈ A, ∑ s ∈ A, conflictMass d K r s) / 2)
      ≤ total (avoid K i) A ((afterDeletion d (K i) x).density A u) := by
    have h1' := h1.card_pos
    rcases (by lia : #A = 1 ∨ (#A = 2 ∨ #A = 3)) with h | h
    · have h0 : 0 ≤ ∑ r ∈ A, ∑ s ∈ A, conflictMass d K r s :=
        sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ by unfold conflictMass; positivity
      have : Subsingleton (A : Set R) :=
        (Set.subsingleton_coe _).mpr fun a ha b hb ↦ card_le_one.mp h.le a ha b hb
      have h2 := hvalid.two_sub_le_total_of_component (H := ⊤) .of_subsingleton hK'
        (fun h ↦ (SimpleGraph.top_adj _ _).mpr (hne' h)) hu0 hu
        (fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) h1 (by lia)
      refine (Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_).trans (by linarith)
      rw [h, Nat.cast_one]
      linarith
    · exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans
        (hvalid.two_rpow_le_total hK' hne' (fun _ _ ↦ rfl) hu0 hu h)
  rw [htotal, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hbound
  exact hbound

private theorem pow_le_ncard_mul_ncard (hR : Fintype.card R ≤ 4) {i j : R} (hij : i ≠ j)
    (x y : V) :
    d ^ (2 * Fintype.card R - 2) ≤ {z : R → V | z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard
      * {z : R → V | z j = y ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard := by
  classical
  have hcard : ∀ i : R, #(univ.erase i) = Fintype.card R - 1 := fun i ↦ by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n + 2 :=
    ⟨_, (Nat.sub_add_cancel (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)).symm⟩
  have hx := two_rpow_mul_pow_le_ncard (K := K) hd hV hK hne hdeg i x ⟨j, hj⟩ (by rw [hcard]; lia)
  have hy := two_rpow_mul_pow_le_ncard (K := K) hd hV hK hne hdeg j y ⟨i, hi⟩ (by rw [hcard]; lia)
  have hsum := sum_erase_erase (conflictMass_comm (d := d) (K := K) hK) (conflictMass_self hne)
  rw [hcard, hsum, show Fintype.card R - 1 = n + 1 by lia] at hx hy
  -- The exponents have a sum of at least `0`, because every row has conflicts of mass at most `2`.
  have h1 := add_sum_erase univ (fun r ↦ ∑ s, conflictMass d K r s) (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) (fun r ↦ ∑ s, conflictMass d K r s) hj
  have h3 := sum_le_card_nsmul ((univ.erase i).erase j) (fun r ↦ ∑ s, conflictMass d K r s) 2
    fun r _ ↦ sum_conflictMass_le hd hV hdeg r
  rw [card_erase_of_mem hj, hcard, show Fintype.card R - 1 - 1 = n by lia, nsmul_eq_mul] at h3
  beta_reduce at h1 h2 h3
  have key : (d : ℝ) ^ (n + 1) * (d : ℝ) ^ (n + 1)
      ≤ ({z : R → V | z i = x ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard : ℝ)
        * ({z : R → V | z j = y ∧ ∀ r s, ¬ K r (z r) s (z s)}.ncard : ℝ) := by
    refine le_trans ?_ (mul_le_mul hx hy (by positivity) (by positivity))
    rw [mul_mul_mul_comm, ← Real.rpow_add two_pos]
    refine le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two ?_)
    push_cast
    linarith
  rw [show 2 * Fintype.card R - 2 = (n + 1) + (n + 1) by lia, pow_add]
  exact_mod_cast key

end

/-- **Two labels in different rows.** There are at most four rows with `2d` labels each, and every
label has at most `d` neighbours in the other rows. For labels `x` and `y` in different rows, the
product of the numbers of independent transversals through `x` and through `y` is at least
`d ^ (2n - 2)`, and so their sum is at least `2 * d ^ (n - 1)`. -/
public theorem pow_le_mul_and_two_mul_pow_le_add {R : Type*} [Fintype R] {L : R → Type*} (d : ℕ)
    (hR : Fintype.card R ≤ 4) (hL : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (hdeg : ∀ v, {u | v.1 ≠ u.1 ∧ G.Adj v u}.ncard ≤ d) {i j : R} (hij : i ≠ j) (x : L i)
    (y : L j) :
    d ^ (2 * Fintype.card R - 2) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        * {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard ∧
    2 * d ^ (Fintype.card R - 1) ≤
      {z : ∀ r, L r | z i = x ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard
        + {z : ∀ r, L r | z j = y ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard := by
  classical
  have h2 : 1 < Fintype.card R := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  -- The second claim follows from the first one.
  have hmean : ∀ {a b : ℕ}, d ^ (2 * Fintype.card R - 2) ≤ a * b →
      d ^ (2 * Fintype.card R - 2) ≤ a * b ∧ 2 * d ^ (Fintype.card R - 1) ≤ a + b := by
    refine fun {a b} h ↦ ⟨h, Nat.mul_self_le_mul_self_iff.mp ?_⟩
    rw [show 2 * Fintype.card R - 2 = (Fintype.card R - 1) + (Fintype.card R - 1) by lia,
      pow_add] at h
    have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      rcases Nat.le_total a b with hab | hab <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab <;>
        linarith [Nat.zero_le (k * k)]
    linarith
  refine hmean ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow (by lia)]
    exact Nat.zero_le _
  have hfin : ∀ r, Finite (L r) := fun r ↦ Nat.finite_of_card_ne_zero (by rw [hL]; lia)
  let e : ∀ r, L r ≃ Fin (2 * d) := fun r ↦ Finite.equivFinOfCardEq (hL r)
  have hdeg' : ∀ r v, {q : R × Fin (2 * d) |
      r ≠ q.1 ∧ G.Adj ⟨r, (e r).symm v⟩ ⟨q.1, (e q.1).symm q.2⟩}.ncard ≤ d := by
    intro r v
    refine (Set.ncard_le_ncard_of_injOn (fun q ↦ (⟨q.1, (e q.1).symm q.2⟩ : Σ r, L r))
      (fun q hq ↦ hq) ?_).trans (hdeg ⟨r, (e r).symm v⟩)
    rintro ⟨s, v⟩ - ⟨t, w⟩ - h
    obtain rfl : s = t := congrArg Sigma.fst h
    exact congrArg (Prod.mk s) ((e s).symm.injective (sigma_mk_injective h))
  -- Labels of all rows are numbered in the same way.
  have hle : ∀ (k : R) (v : L k), {z : R → Fin (2 * d) | z k = e k v ∧
      ∀ r s, ¬ (r ≠ s ∧ G.Adj ⟨r, (e r).symm (z r)⟩ ⟨s, (e s).symm (z s)⟩)}.ncard
      ≤ {z : ∀ r, L r | z k = v ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, z r⟩ ⟨s, z s⟩}.ncard := by
    intro k v
    refine Set.ncard_le_ncard_of_injOn (fun z r ↦ (e r).symm (z r)) (fun z hz ↦ ⟨?_, ?_⟩) ?_
    · exact (congrArg (e k).symm hz.1).trans ((e k).symm_apply_apply v)
    · exact fun r s hrs h ↦ hz.2 r s ⟨hrs, h⟩
    · exact fun z _ z' _ h ↦ funext fun r ↦ (e r).symm.injective (congrFun h r)
  exact (pow_le_ncard_mul_ncard hd (Fintype.card_fin _)
    (K := fun r v s w ↦ r ≠ s ∧ G.Adj ⟨r, (e r).symm v⟩ ⟨s, (e s).symm w⟩)
    (fun h ↦ ⟨h.1.symm, h.2.symm⟩) (fun h ↦ h.1) hdeg' hR hij (e i x) (e j y)).trans
      (Nat.mul_le_mul (hle i x) (hle j y))

end OneFreeRow
