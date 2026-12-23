module

public import WeakLinks.Drawn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages for one draw

For a random choice of a block we bound the average number of neighbours of a label, and the
probability of a conflict inside the choice.
-/

@[expose] public noncomputable section

namespace WeakLinks

open Finset hiding expect
open Real ProductLaw
open scoped Classical

variable {R B : Type} [Fintype R] {d m k : ℕ} {G : SimpleGraph (R × Fin (2 * d))}
  {b : R → B} {F δ : ℝ} {β : B}

/-- The number of neighbours of the label `u` in a choice of another block. -/
def hits (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (u : R × Fin (2 * d)) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : ℕ :=
  #{s : {r // b r = β} | b s.1 ≠ b u.1 ∧ G.Adj u (s.1, y s)}

theorem hits_eq_zero {u : R × Fin (2 * d)} (h : b u.1 = β) (y : {r // b r = β} → Fin (2 * d)) :
    hits G b u β y = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s _ hs ↦ hs.1 (s.2.trans h.symm))

theorem hits_le (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (u : R × Fin (2 * d)) (β : B)
    (y : {r // b r = β} → Fin (2 * d)) : (hits G b u β y : ℝ) ≤ k :=
  Nat.cast_le.mpr ((card_filter_le _ _).trans (card_univ.trans_le (hcard β)))

omit [Fintype R] in
theorem label_eq (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) (t : Fin m) {r : R}
    (hr : b r = β) : label b x (r, t) = (r, x (β, t) ⟨r, hr⟩) := by
  subst hr
  rfl

/-- The degree of a point in the sample. -/
theorem card_adj_eq [Fintype B] (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d))
    (p : R × Fin m) :
    #{q | (sampleGraph G b x).Adj p q} = ∑ c, hits G b (label b x p) c.1 (x c) := by
  rw [card_eq_sum_card_fiberwise (f := fun q : R × Fin m ↦ (b q.1, q.2)) (t := univ)
    fun _ _ ↦ mem_coe.mpr (mem_univ _)]
  refine sum_congr rfl fun c _ ↦ Eq.symm ?_
  obtain ⟨β, t⟩ := c
  refine card_bij (fun s _ ↦ (s.1, t)) (fun s hs ↦ ?_) (fun s _ s' _ h ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨r, hr⟩ := s
    obtain ⟨h1, h2⟩ := (mem_filter.mp hs).2
    have h3 : label b x (r, t) = (r, x (β, t) ⟨r, hr⟩) := label_eq x t hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1.symm, ?_⟩, Prod.ext hr rfl⟩
    rw [h3]
    exact h2
  · exact Subtype.ext (congrArg Prod.fst h)
  · obtain ⟨h1, h2⟩ := mem_filter.mp hq
    obtain ⟨r, t'⟩ := q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨h3, h4⟩ := (mem_filter.mp h1).2
    exact ⟨⟨r, rfl⟩, mem_filter.mpr ⟨mem_univ _, h3.symm, h4⟩, rfl⟩

/-! ## The number of neighbours -/

section
variable {ν : ({r // b r = β} → Fin (2 * d)) → ℝ}

theorem sum_mul_apply (hν : IsBlockLaw G b F δ β ν) (s : {r // b r = β}) (g : Fin (2 * d) → ℝ) :
    ∑ y, ν y * g (y s) = ∑ w, 1 / (2 * d) * g w := by
  calc ∑ y, ν y * g (y s) = ∑ y, ∑ w, (if y s = w then ν y else 0) * g w :=
        sum_congr rfl fun y _ ↦ by
          rw [sum_eq_single (y s) (fun w _ hw ↦ by rw [ite_eq_right hw.symm, zero_mul])
            fun h ↦ absurd (mem_univ _) h, ite_eq_left rfl]
    _ = ∑ w, ∑ y, (if y s = w then ν y else 0) * g w := sum_comm
    _ = _ := sum_congr rfl fun w _ ↦ by rw [← sum_mul, hν.marginal s w]

theorem sum_mul_hits (hν : IsBlockLaw G b F δ β ν) (u : R × Fin (2 * d)) :
    ∑ y, ν y * (hits G b u β y : ℝ) = ∑ s : {r // b r = β}, ∑ w,
      (1 / (2 * d) : ℝ) * if b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w) then 1 else 0 := by
  have h1 : ∀ y, ν y * (hits G b u β y : ℝ) =
      ∑ s, ν y * if b s.1 ≠ b u.1 ∧ G.Adj u (s.1, y s) then 1 else 0 := fun y ↦ by
    rw [hits, card_filter, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  rw [sum_congr rfl fun y _ ↦ h1 y, sum_comm]
  exact sum_congr rfl fun s _ ↦
    sum_mul_apply hν s fun w ↦ if b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w) then 1 else 0

end

theorem sum_ite_eq_ncard (P : R × Fin (2 * d) → Prop) {_ : DecidablePred P} :
    ∑ u, (if P u then (1 : ℝ) else 0) = {u | P u}.ncard := by
  rw [sum_boole, ← Set.ncard_coe_finset]
  exact congrArg (fun s : Set (R × Fin (2 * d)) ↦ (s.ncard : ℝ)) (by ext u; simp)

omit [Fintype R] in
theorem theta_nonneg (u : R × Fin (2 * d)) : 0 ≤ theta G b u := by
  unfold theta
  positivity

theorem theta_le_one (hd : 0 < d) (hdeg : ∀ v, degree G v ≤ d) (u : R × Fin (2 * d)) :
    theta G b u ≤ 1 := by
  refine (div_le_one₀ (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr (le_trans ?_ (hdeg u)))
  exact Set.ncard_le_ncard (fun v hv ↦ ⟨fun h ↦ hv.1 (congrArg b h), hv.2⟩) (Set.toFinite _)

section
variable [Fintype B] {ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

/-- One draw from every block contains on average `theta / 2` neighbours of a label. -/
theorem sum_blocks_hits (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (u : R × Fin (2 * d)) :
    ∑ β, ∑ y, ν β y * (hits G b u β y : ℝ) = theta G b u / 2 := by
  rw [sum_congr rfl fun β _ ↦ sum_mul_hits (hν β) u,
    Fintype.sum_fiberwise b fun s ↦ ∑ w, 1 / (2 * d : ℝ) *
      if b s ≠ b u.1 ∧ G.Adj u (s, w) then 1 else 0,
    ← Fintype.sum_prod_type fun v : R × Fin (2 * d) ↦ 1 / (2 * d : ℝ) *
      if b v.1 ≠ b u.1 ∧ G.Adj u v then 1 else 0, ← mul_sum, sum_ite_eq_ncard, theta, outside]
  ring

theorem sum_draws_hits_le (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (u : R × Fin (2 * d))
    (J : Finset (B × Fin m)) :
    ∑ c ∈ J, ∑ y, ν c.1 y * (hits G b u c.1 y : ℝ) ≤ theta G b u * m / 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun c _ _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg ((hν c.1).nonneg y) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Fintype.sum_prod_type, sum_comm, sum_congr rfl fun t _ ↦ sum_blocks_hits hν u, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

/-- The average number of labels in other blocks that are adjacent to a choice. -/
theorem sum_labels_hits_le {ν : ({r // b r = β} → Fin (2 * d)) → ℝ} (hd : 0 < d)
    (hdeg : ∀ v, degree G v ≤ d) (hcard : Fintype.card {r // b r = β} ≤ k)
    (hν : IsBlockLaw G b F δ β ν) :
    ∑ u, ∑ y, ν y * (hits G b u β y : ℝ) ≤ k * d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ∀ s : {r // b r = β}, ∑ u : R × Fin (2 * d), ∑ w,
      1 / (2 * d : ℝ) * (if b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w) then 1 else 0) ≤ d := fun s ↦ by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (1 / 2) fun w _ ↦ ?_).trans_eq ?_
    · rw [← mul_sum, sum_ite_eq_ncard fun u : R × Fin (2 * d) ↦ b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w)]
      have h3 : {u : R × Fin (2 * d) | b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w)} ⊆
          {u | u.1 ≠ s.1 ∧ G.Adj (s.1, w) u} :=
        fun u hu ↦ ⟨fun h ↦ hu.1 (congrArg b h).symm, hu.2.symm⟩
      have h2 : ({u : R × Fin (2 * d) | b s.1 ≠ b u.1 ∧ G.Adj u (s.1, w)}.ncard : ℝ) ≤ d :=
        Nat.cast_le.mpr ((Set.ncard_le_ncard h3 (Set.toFinite _)).trans (hdeg (s.1, w)))
      calc 1 / (2 * d : ℝ) * _ ≤ 1 / (2 * d) * d := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 2 := by field_simp
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  rw [sum_congr rfl fun u _ ↦ sum_mul_hits hν u, sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun s _ ↦ h1 s).trans ?_
  rw [card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hd'.le

/-! ## Conflicts inside a choice -/

theorem sum_conflict_le {ν : ({r // b r = β} → Fin (2 * d)) → ℝ} (hd : 0 < d) (hF : 1 ≤ F)
    (hδ : 0 ≤ δ) (hν : IsBlockLaw G b F (δ * d) β ν) {r s : {r // b r = β}} (hrs : r ≠ s) :
    ∑ y, ν y * (if G.Adj (r.1, y r) (s.1, y s) then 1 else 0) ≤ F * δ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hl : Light G (δ * d) r.1 s.1
  swap
  · refine (sum_eq_zero fun y _ ↦ ?_).trans_le (by positivity)
    by_cases hy : ν y = 0
    · rw [hy, zero_mul]
    · rw [ite_eq_right fun h ↦ hl (hν.conflict y hy r s hrs h), mul_zero]
  have h1 : ∀ y, ν y * (if G.Adj (r.1, y r) (s.1, y s) then (1 : ℝ) else 0) =
      ∑ v, ∑ v', (if G.Adj (r.1, v) (s.1, v') then 1 else 0) *
        (ν y * if y r = v ∧ y s = v' then 1 else 0) := fun y ↦ by
    rw [sum_eq_single (y r) (fun v _ hv ↦ sum_eq_zero fun v' _ ↦ by
        rw [show (if y r = v ∧ y s = v' then (1 : ℝ) else 0) = 0 from
          ite_eq_right fun h ↦ hv h.1.symm, mul_zero, mul_zero]) fun h ↦ absurd (mem_univ _) h,
      sum_eq_single (y s) (fun v' _ hv ↦ by
        rw [show (if y r = y r ∧ y s = v' then (1 : ℝ) else 0) = 0 from
          ite_eq_right fun h ↦ hv h.2.symm, mul_zero, mul_zero]) fun h ↦ absurd (mem_univ _) h,
      ite_eq_left (⟨rfl, rfl⟩ : y r = y r ∧ y s = y s), mul_one, mul_comm]
  have h2 : ∀ v, ∑ v', (if G.Adj (r.1, v) (s.1, v') then (1 : ℝ) else 0) ≤ δ * d := fun v ↦ by
    refine le_trans (le_of_eq ?_) (hl.1 v)
    rw [sum_boole, ← Set.ncard_coe_finset]
    exact congrArg (fun s : Set (Fin (2 * d)) ↦ (s.ncard : ℝ)) (by ext w; simp)
  rw [sum_congr rfl fun y _ ↦ h1 y, sum_comm]
  calc ∑ v, ∑ y, ∑ v', (if G.Adj (r.1, v) (s.1, v') then 1 else 0) *
        (ν y * if y r = v ∧ y s = v' then 1 else 0)
      ≤ ∑ _v : Fin (2 * d), δ * d * (F * (1 / (2 * d) ^ 2)) := sum_le_sum fun v _ ↦ by
        rw [sum_comm]
        refine (sum_le_sum fun v' _ ↦ ?_).trans ((sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (h2 v) (by positivity)))
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_pair_le hd hν hrs v v') (by split_ifs <;> norm_num)
    _ = F * δ / 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ F * δ := half_le_self (by positivity)

/-- The probability of a conflict inside a choice. -/
theorem sum_improper_le {ν : ({r // b r = β} → Fin (2 * d)) → ℝ} (hd : 0 < d) (hF : 1 ≤ F)
    (hδ : 0 ≤ δ) (hcard : Fintype.card {r // b r = β} ≤ k) (hν : IsBlockLaw G b F (δ * d) β ν) :
    ∑ y, ν y * (if ¬Proper G b β y then 1 else 0) ≤ k ^ 2 * (F * δ) := by
  let s : Finset ({r // b r = β} × {r // b r = β}) := {q | q.1 ≠ q.2}
  have h1 : ∀ y, ν y * (if ¬Proper G b β y then (1 : ℝ) else 0) ≤
      ∑ q ∈ s, ν y * if G.Adj (q.1.1, y q.1) (q.2.1, y q.2) then 1 else 0 := fun y ↦ by
    have h2 : ∀ q ∈ s, 0 ≤ ν y * if G.Adj (q.1.1, y q.1) (q.2.1, y q.2) then (1 : ℝ) else 0 :=
      fun q _ ↦ mul_nonneg (hν.nonneg y) (by split_ifs <;> norm_num)
    by_cases h : Proper G b β y
    · rw [ite_eq_right (not_not.mpr h), mul_zero]
      exact sum_nonneg h2
    · rw [ite_eq_left h]
      unfold Proper at h
      push Not at h
      obtain ⟨r, r', hne, hadj⟩ := h
      refine le_trans (le_of_eq ?_) (single_le_sum h2
        (mem_filter.mpr ⟨mem_univ (r, r'), hne⟩ : (r, r') ∈ s))
      rw [ite_eq_left hadj]
  refine (sum_le_sum fun y _ ↦ h1 y).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun q hq ↦
    sum_conflict_le hd hF hδ hν (mem_filter.mp hq).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h3 : #s ≤ k ^ 2 := (card_filter_le _ _).trans (by
    rw [card_univ, Fintype.card_prod, sq]
    exact Nat.mul_le_mul hcard hcard)
  exact_mod_cast h3

end WeakLinks
