module

public import ClearRows.RingBlocks.Load
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The number of added conflicts

* `cross_few`: a block has few added conflicts with all other blocks.
* `sum_cross_le`: the number of all added conflicts, up to those of the plain states, is small
  compared with the gain.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ} {β : ZMod n → ℕ} {b : Bool}
  {w : ZMod n × Bool → ZMod n → Bool} {S : Finset (ZMod n × Bool)}

lemma plain_nonneg (h : Rows P a) (u v : ZMod n) : 0 ≤ plain G a P b u v :=
  mean_nonneg h.nonneg fun x ↦ mul_nonneg (pat_nonneg _ _ x) (hit_nonneg u v x)

lemma plain_self (u : ZMod n) : plain G a P b u u = 0 := by
  simp [plain, hit_self, mean]

lemma cross_comm (j k : ℕ) : cross G a P β b w S j k = cross G a P β b w S k j := by
  unfold cross
  refine congrArg _ (funext fun x ↦ ?_)
  rw [pair_comm, sum_comm]
  simp only [hit_comm (G := G) (a := a)]

lemma cross_nonneg (h : Rows P a) (j k : ℕ) : 0 ≤ cross G a P β b w S j k :=
  mean_nonneg h.nonneg fun x ↦ mul_nonneg (prod_nonneg fun l _ ↦ weight_nonneg h l x)
    (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hit_nonneg u v x)

variable (h : Close G a P)
include h

/-- The added conflicts of the labels of a block, counted with the function `g`. -/
lemma sum_near_le (L : Layout β w S) (j : ℕ) {T : Finset (ZMod n)}
    (hT : ∀ u ∈ rows β j, u ∉ T) {g : (ZMod n → V) → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    ∑ u ∈ rows β j, ∑ v ∈ T, mean P (fun x ↦ g x * near G a P u v (x u)) ≤
      7 / 500 * mean P g := by
  have h1 := sum_le_card_nsmul _ _ _ fun u hu ↦
    sum_mean_near_le h.toRows (h.load u) (hT u hu) g0
  have h2 : (#(rows β j) : ℝ) ≤ 7 := by exact_mod_cast L.size j
  rw [nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_right h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 500) (mean_nonneg h.nonneg g0))
  linarith

/-- A sum over the rows of other blocks. -/
lemma sum_blocks_near_le (L : Layout β w S) (j : ℕ) {T : Finset ℕ} (hj : j ∉ T)
    {g : (ZMod n → V) → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    ∑ k ∈ T, ∑ u ∈ rows β j, ∑ v ∈ rows β k,
      mean P (fun x ↦ g x * near G a P u v (x u)) ≤ 7 / 500 * mean P g := by
  rw [sum_comm]
  have e (u : ZMod n) : ∑ k ∈ T, ∑ v ∈ rows β k, mean P (fun x ↦ g x * near G a P u v (x u)) =
      ∑ v with β v ∈ T, mean P (fun x ↦ g x * near G a P u v (x u)) := by
    rw [← sum_fiberwise_of_maps_to (g := β) fun v hv ↦ (mem_filter.mp hv).2]
    refine sum_congr rfl fun k hk ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [mem_rows, mem_filter, mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨hv ▸ hk, hv⟩, fun hv ↦ hv.2⟩
  simp only [e]
  exact sum_near_le h L j (fun u hu hu' ↦ hj (mem_rows.mp hu ▸ (mem_filter.mp hu').2)) g0

omit h [Fintype V] in
/-- The other blocks. -/
lemma dependsOn_compl {f : (ZMod n → V) → ℝ} {j k : ℕ} (hjk : j ≠ k)
    (hf : DependsOn f (rows β j : Set (ZMod n))) : DependsOn f (rows β k : Set (ZMod n))ᶜ :=
  hf.mono fun _ hu hu' ↦ hjk ((mem_rows.mp (mem_coe.mp hu)).symm.trans (mem_rows.mp hu'))

omit h in
lemma cross_eq {j k : ℕ} (hjk : j ≠ k) : cross G a P β b w S j k =
    ∑ u ∈ rows β j, ∑ v ∈ rows β k,
      mean P fun x ↦ weight G a P β b w S j x * weight G a P β b w S k x * hit G a u v x := by
  simp only [cross, prod_pair hjk, mul_sum, mean_sum]

/-- Two blocks. -/
lemma cross_le {j k : ℕ} (L : Layout β w S) (hjk : j ≠ k) : cross G a P β b w S j k ≤
    6 * ∑ u ∈ rows β j, ∑ v ∈ rows β k,
      mean P fun x ↦ weight G a P β b w S j x * near G a P u v (x u) := by
  rw [cross_eq hjk, mul_sum]
  refine sum_le_sum fun u hu ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun v hv ↦ mean_weight_hit_le h L (mem_rows.mp hu ▸ hjk) (mem_rows.mp hv)
    (dependsOn_compl hjk (dependsOn_weight L j)) (weight_nonneg h.toRows j)

/-- Two blocks, with the plain states separated. -/
lemma cross_le_plain {j k : ℕ} (L : Layout β w S) (hjk : j ≠ k) : cross G a P β b w S j k ≤
    ∑ u ∈ rows β j, ∑ v ∈ rows β k, plain G a P b u v +
      6 * ∑ u ∈ rows β j, ∑ v ∈ rows β k,
        mean P (fun x ↦ defects G a P β w S j x * near G a P u v (x u)) +
      ∑ u ∈ rows β k, ∑ v ∈ rows β j,
        mean P (fun x ↦ defects G a P β w S k x * near G a P u v (x u)) := by
  rw [cross_eq hjk, sum_comm (s := rows β k), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun u hu ↦ ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v hv ↦ ?_
  have hu' := mem_rows.mp hu
  have hv' := mem_rows.mp hv
  let c (_ : ZMod n) : Bool := b
  have e (x : ZMod n → V) :
      weight G a P β b w S j x * weight G a P β b w S k x * hit G a u v x =
        pat a (rows β j ∪ rows β k) c x * hit G a u v x +
          defects G a P β w S j x * weight G a P β b w S k x * hit G a u v x +
            defects G a P β w S k x * pat a (rows β j) c x * hit G a v u x := by
    have hd : Disjoint (rows β j) (rows β k) := disjoint_left.mpr fun i hi hi' ↦
      hjk ((mem_rows.mp hi).symm.trans (mem_rows.mp hi'))
    rw [pat, prod_union hd, hit_comm v u, weight, weight, pat, pat]
    ring
  simp only [e]
  rw [mean_add, mean_add]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) ?_
  · exact mean_pat_pair h.toRows c (mem_union_left _ hu) (mem_union_right _ hv)
      fun y z ↦ if Added G a u v y z then 1 else 0
  · exact mean_weight_hit_le h L (hu' ▸ hjk) hv' (dependsOn_compl hjk (dependsOn_defects L j))
      (defects_nonneg h.toRows j)
  · exact mean_pat_hit_le h.toRows c (fun h' ↦ hjk ((mem_rows.mp h').symm.trans hv')) hu
      (dependsOn_compl hjk.symm (dependsOn_defects L k)) (defects_nonneg h.toRows k)

/-- A defect and two rows of its block. -/
lemma mean_defect_hit_self {s : ZMod n × Bool} {u v : ZMod n} (hu : β u = β s.1)
    (hv : β v = β s.1) (huv : u ≠ v) :
    mean P (fun x ↦ defect G a P β w s x * hit G a u v x) ≤
      mean P (fun x ↦ defect G a P β w s x * near G a P u v (x u)) +
        mean P fun x ↦ defect G a P β w s x * near G a P v u (x v) := by
  have D0 := defect_nonneg (G := G) (β := β) (w := w) h.toRows s
  have N0 (u v : ZMod n) : 0 ≤ mean P fun x ↦ defect G a P β w s x * near G a P u v (x u) :=
    mean_nonneg h.nonneg fun x ↦ mul_nonneg (D0 x) (near_nonneg h.toRows _ _ _)
  -- Only the half of the row `v` matters.
  have free {u v : ZMod n} (hv : β v = β s.1) (huv : u ≠ v) (h1 : s.1 ≠ v) (h2 : s.1 + 1 ≠ v) :
      mean P (fun x ↦ defect G a P β w s x * hit G a u v x) ≤
        mean P fun x ↦ defect G a P β w s x * near G a P u v (x u) := by
    let K (x : ZMod n → V) : ℝ := cut G a P s.1 / miss G a P s.1 *
      (pat a ((rows β (β s.1)).erase v) (w s) x * lack G a s.1 (x s.1) (x (s.1 + 1)))
    have e (x : ZMod n → V) :
        defect G a P β w s x = (if a v (x v) = w s v then 2 else 0) * K x := by
      simp only [defect, K]
      rw [pat, ← mul_prod_erase _ _ (mem_rows.mpr hv), pat]
      ring
    have Kd (x : ZMod n → V) (z : V) : K (update x v z) = K x := by
      simp only [K]
      rw [DependsOn.update_eq (dependsOn_pat _ (w s)) (by simp), update_of_ne h1, update_of_ne h2]
    have K0 (x : ZMod n → V) : 0 ≤ K x := mul_nonneg (rate_nonneg h.toRows _)
      (mul_nonneg (pat_nonneg _ _ x) (lack_nonneg' _ _ _))
    simp only [e]
    refine (mean_hit_le h.toRows huv _ Kd K0).trans (le_of_eq ?_)
    rw [← mean_half h.toRows v (w s v) fun x z ↦ by rw [Kd, update_of_ne huv]]
    exact congrArg _ (funext fun x ↦ by ring)
  by_cases h1 : s.1 ≠ v ∧ s.1 + 1 ≠ v
  · exact (free hv huv h1.1 h1.2).trans (le_add_of_nonneg_right (N0 v u))
  by_cases h2 : s.1 ≠ u ∧ s.1 + 1 ≠ u
  · simp only [hit_comm u v]
    exact (free hu huv.symm h2.1 h2.2).trans (le_add_of_nonneg_left (N0 u v))
  -- A conflict between the two rows of the place is a ring conflict.
  refine le_trans (le_of_eq ?_) (add_nonneg (N0 u v) (N0 v u))
  refine sum_eq_zero fun x _ ↦ mul_eq_zero_of_right _ ?_
  by_cases hl : lack G a s.1 (x s.1) (x (s.1 + 1)) = 0
  · simp [defect, hl]
  refine mul_eq_zero_of_right _ (ite_eq_right fun hA ↦ hA.2 ?_)
  have hl' : a s.1 (x s.1) = false ∧ a (s.1 + 1) (x (s.1 + 1)) = true := by
    by_contra h'
    exact hl (ite_eq_right fun h'' ↦ h' ⟨h''.1, h''.2.1⟩)
  have hp : s.1 = u ∧ s.1 + 1 = v ∨ s.1 = v ∧ s.1 + 1 = u := by
    have h1' : s.1 = v ∨ s.1 + 1 = v := by
      by_contra h'
      exact h1 (not_or.mp h')
    have h2' : s.1 = u ∨ s.1 + 1 = u := by
      by_contra h'
      exact h2 (not_or.mp h')
    rcases h1' with e | e <;> rcases h2' with e' | e'
    · exact absurd (e'.symm.trans e) huv
    · exact Or.inr ⟨e, e'⟩
    · exact Or.inl ⟨e', e⟩
    · exact absurd (e'.symm.trans e) huv
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [place, hl'.1, hl'.2]

/-- One block. -/
lemma cross_self_le (L : Layout β w S) (j : ℕ) : cross G a P β b w S j j ≤
    ∑ u ∈ rows β j, ∑ v ∈ rows β j, plain G a P b u v + 14 / 500 * gain G a P β S j := by
  let c (_ : ZMod n) : Bool := b
  have h1 : cross G a P β b w S j j = ∑ u ∈ rows β j, ∑ v ∈ rows β j, plain G a P b u v +
      ∑ s ∈ S with β s.1 = j, ∑ u ∈ rows β j, ∑ v ∈ rows β j,
        mean P fun x ↦ defect G a P β w s x * hit G a u v x := by
    have e (x : ZMod n → V) : (∏ l ∈ {j, j}, weight G a P β b w S l x) *
        ∑ u ∈ rows β j, ∑ v ∈ rows β j, hit G a u v x =
          ∑ u ∈ rows β j, ∑ v ∈ rows β j, pat a (rows β j) c x * hit G a u v x +
            ∑ s ∈ S with β s.1 = j, ∑ u ∈ rows β j, ∑ v ∈ rows β j,
              defect G a P β w s x * hit G a u v x := by
      rw [pair_eq_singleton, prod_singleton, weight, defects, add_mul, sum_mul]
      simp only [mul_sum]
      rfl
    simp only [cross, e, mean_add, mean_sum]
    congr 1
    exact sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦
      mean_pat_pair h.toRows c hu hv fun y z ↦ if Added G a u v y z then 1 else 0
  rw [h1, gain, mul_sum]
  refine add_le_add_right (sum_le_sum fun s hs ↦ ?_) _
  obtain ⟨hS, hj⟩ := mem_filter.mp hs
  subst hj
  let X (u v : ZMod n) : ℝ := mean P fun x ↦ defect G a P β w s x * near G a P u v (x u)
  have D0 := defect_nonneg (G := G) (β := β) (w := w) h.toRows s
  have X0 (u v : ZMod n) : 0 ≤ X u v :=
    mean_nonneg h.nonneg fun x ↦ mul_nonneg (D0 x) (near_nonneg h.toRows _ _ _)
  have h2 : ∑ u ∈ rows β (β s.1), ∑ v ∈ (rows β (β s.1)).erase u, X u v ≤
      7 / 500 * cut G a P s.1 := by
    have h3 := sum_le_card_nsmul _ _ _ fun u (_ : u ∈ rows β (β s.1)) ↦
      sum_mean_near_le h.toRows (h.load u) (notMem_erase u (rows β (β s.1))) D0
    have h4 : (#(rows β (β s.1)) : ℝ) ≤ 7 := by exact_mod_cast L.size _
    rw [nsmul_eq_mul, mean_defect h L hS] at h3
    have h5 := mul_le_mul_of_nonneg_right h4
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 500) (cut_nonneg (G := G) h.toRows s.1))
    exact h3.trans (by linarith)
  have swap : ∑ u ∈ rows β (β s.1), ∑ v ∈ (rows β (β s.1)).erase u, X v u =
      ∑ u ∈ rows β (β s.1), ∑ v ∈ (rows β (β s.1)).erase u, X u v :=
    sum_comm' fun u v ↦ by simp only [mem_erase]; tauto
  calc _ ≤ ∑ u ∈ rows β (β s.1), ∑ v ∈ (rows β (β s.1)).erase u, (X u v + X v u) := by
        refine sum_le_sum fun u hu ↦ ?_
        rw [← add_sum_erase _ _ hu]
        have : mean P (fun x ↦ defect G a P β w s x * hit G a u u x) = 0 := by
          simp [hit_self, mean]
        rw [this, zero_add]
        exact sum_le_sum fun v hv ↦ mean_defect_hit_self h (mem_rows.mp hu)
          (mem_rows.mp (mem_of_mem_erase hv)) (ne_of_mem_erase hv).symm
    _ ≤ 14 / 500 * cut G a P s.1 := by
        simp only [sum_add_distrib]
        rw [swap]
        linarith

/-- The plain states of one block. -/
lemma sum_plain_le (L : Layout β w S) (j : ℕ) :
    ∑ u ∈ rows β j, ∑ v ∈ rows β j, plain G a P b u v ≤ 7 / 500 := by
  have h1 (u : ZMod n) : ∑ v ∈ rows β j, plain G a P b u v ≤ 1 / 500 := by
    calc _ ≤ ∑ v ∈ univ.erase u, plain G a P b u v := by
          have e : ∑ v ∈ univ.erase u, plain G a P b u v = ∑ v, plain G a P b u v := by
            rw [← sum_erase_add _ _ (mem_univ u), plain_self, add_zero]
          rw [e]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ ↦ plain_nonneg h.toRows u v
      _ ≤ ∑ v ∈ univ.erase u,
            mean P (fun x ↦ (if a u (x u) = b then 2 else 0) * near G a P u v (x u)) := by
          refine sum_le_sum fun v hv ↦ ?_
          have huv := (ne_of_mem_erase hv).symm
          have e (x : ZMod n → V) : pat a {u, v} (fun _ ↦ b) x * hit G a u v x =
              (if a v (x v) = b then 2 else 0) * (if a u (x u) = b then 2 else 0) *
                hit G a u v x := by
            rw [pat, prod_pair huv]
            ring
          simp only [plain, e]
          exact mean_hit_le h.toRows huv b (fun x z ↦ by rw [update_of_ne huv])
            fun x ↦ by split_ifs <;> norm_num
      _ ≤ 1 / 500 * mean P (fun x ↦ if a u (x u) = b then 2 else 0) :=
          sum_mean_near_le h.toRows (h.load u) (notMem_erase u univ)
            fun x ↦ by split_ifs <;> norm_num
      _ = 1 / 500 := by
          have := mean_half h.toRows u b (K := fun _ ↦ 1) fun _ _ ↦ rfl
          simp only [mul_one] at this
          rw [this, mean_one h.sum_one, mul_one]
  have h2 := sum_le_card_nsmul _ _ _ fun u (_ : u ∈ rows β j) ↦ h1 u
  have h3 : (#(rows β j) : ℝ) ≤ 7 := by exact_mod_cast L.size j
  rw [nsmul_eq_mul] at h2
  linarith

/-- **A block has few added conflicts.** -/
theorem cross_few (L : Layout β w S) {j : ℕ} {T : Finset ℕ} (hj : j ∉ T) :
    cross G a P β b w S j j / 2 + ∑ k ∈ T, cross G a P β b w S j k ≤ 1 / 10 := by
  have h1 := cross_self_le (b := b) h L j
  have h2 := sum_plain_le (b := b) h L j
  have h3 := gain_le (G := G) (a := a) (P := P) L j
  have h4 := sum_le_sum fun k hk ↦
    cross_le (b := b) h L (ne_of_mem_of_not_mem hk hj).symm
  have h5 := sum_blocks_near_le h L j hj
    (weight_nonneg (G := G) (β := β) (b := b) (w := w) (S := S) h.toRows j)
  rw [← mul_sum] at h4
  rw [mean_weight h L] at h5
  linarith

/-- **The number of all added conflicts.** -/
theorem sum_cross_le (L : Layout β w S) (T : Finset ℕ) (hT : ∀ i, β i ∈ T) :
    ∑ j ∈ T, ∑ k ∈ T, cross G a P β b w S j k ≤
      ∑ u, ∑ v, plain G a P b u v + 63 / 500 * ∑ j ∈ T, gain G a P β S j := by
  let X (j k : ℕ) : ℝ := ∑ u ∈ rows β j, ∑ v ∈ rows β k,
    mean P fun x ↦ defects G a P β w S j x * near G a P u v (x u)
  let Y (j k : ℕ) : ℝ := ∑ u ∈ rows β j, ∑ v ∈ rows β k, plain G a P b u v
  have h1 : ∑ j ∈ T, ∑ k ∈ T.erase j, X j k ≤ 7 / 500 * ∑ j ∈ T, gain G a P β S j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [← mean_defects h L]
    exact sum_blocks_near_le h L j (notMem_erase j T) (defects_nonneg h.toRows j)
  have swap : ∑ j ∈ T, ∑ k ∈ T.erase j, X k j = ∑ j ∈ T, ∑ k ∈ T.erase j, X j k :=
    sum_comm' fun j k ↦ by simp only [mem_erase]; tauto
  have fiber (f : ZMod n → ℝ) : ∑ j ∈ T, ∑ u ∈ rows β j, f u = ∑ u, f u :=
    sum_fiberwise_of_maps_to (fun u _ ↦ hT u) f
  have hY : ∑ j ∈ T, ∑ k ∈ T, Y j k = ∑ u, ∑ v, plain G a P b u v := by
    rw [← fiber]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ ↦ fiber _
  have h2 : ∑ j ∈ T, ∑ k ∈ T, cross G a P β b w S j k ≤ ∑ j ∈ T, (∑ k ∈ T, Y j k +
      14 / 500 * gain G a P β S j + 6 * ∑ k ∈ T.erase j, X j k + ∑ k ∈ T.erase j, X k j) := by
    refine sum_le_sum fun j hj ↦ ?_
    rw [← add_sum_erase _ _ hj, ← add_sum_erase _ (Y j) hj, mul_sum]
    have h3 := cross_self_le (b := b) h L j
    have h4 := sum_le_sum fun k (hk : k ∈ T.erase j) ↦
      cross_le_plain (b := b) h L (ne_of_mem_erase hk).symm
    simp only [sum_add_distrib] at h4
    simp only [X, Y]
    linarith
  simp only [sum_add_distrib, ← mul_sum, hY, swap] at h2
  linarith

end ClearRows.RingBlocks
