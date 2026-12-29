import Activity.Expansion

/-!
# Freeing conflicts between marked labels

With k marks selected, charge each ordered conflicting pair (7−2k)/6.
The charge can be negative. Its sum is at most one, and vanishes on the
choices that were already allowed. Two applications of `total_chosen_mul`
reduce the lower bound to the mean number of remaining marks.
-/

open Finset Function FreeLabel Neutral
open scoped Classical

namespace Weight.Sharp

variable {R : Type*} {L : R → Type*} {G : SimpleGraph (Σ r, L r)}
  {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}
  {F K : Finset (Σ r, L r)}

/-- Free the labels in K, retaining all original conflicts inside F. -/
def stage (G : SimpleGraph (Σ r, L r)) (F K : Finset (Σ r, L r)) :
    SimpleGraph (Σ r, L r) where
  Adj u v := G.Adj u v ∧ ((u ∈ F ∧ v ∈ F) ∨ (u ∉ K ∧ v ∉ K))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

noncomputable def inside (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (F : Finset (Σ r, L r)) (u : Σ r, L r) : ℝ :=
  ∑ v ∈ F, conflict G u v * m v

noncomputable def picked (F : Finset (Σ r, L r)) (x : ∀ i, Option (L i)) : ℝ :=
  ∑ v ∈ F, chosen v x

noncomputable def score (G : SimpleGraph (Σ r, L r)) (F : Finset (Σ r, L r))
    (x : ∀ i, Option (L i)) : ℝ :=
  ∑ u ∈ F, ∑ v ∈ F, conflict G u v *
    (chosen u x * (chosen v x * ((7 - 2*picked F x)/6)))

theorem score_eq (G : SimpleGraph (Σ r, L r)) (F : Finset (Σ r, L r))
    (x : ∀ i, Option (L i)) :
    let T := F.filter fun v => x v.1 = some v.2
    score G F x = (∑ u ∈ T, ∑ v ∈ T, conflict G u v) * ((7 - 2*(#T : ℝ))/6) := by
  intro T
  have ht : picked F x = (#T : ℝ) := by
    unfold T picked
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by unfold chosen; split_ifs <;> simp
  rw [score, ht, sum_mul]
  unfold T
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : x u.1 = some u.2
  · rw [ite_eq_left hu, sum_mul]
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : x v.1 = some v.2 <;> simp [chosen, hu, hv]
  · simp [chosen, hu]

theorem score_le_one (G : SimpleGraph (Σ r, L r)) (F : Finset (Σ r, L r))
    (x : ∀ i, Option (L i)) : score G F x ≤ 1 := by
  rw [score_eq]
  set T := F.filter fun v => x v.1 = some v.2
  have hp : 0 ≤ ∑ u ∈ T, ∑ v ∈ T, conflict G u v :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => conflict_nonneg u v
  have hq : ∑ u ∈ T, ∑ v ∈ T, conflict G u v ≤ (#T : ℝ) * ((#T : ℝ)-1) := by
    calc
      _ ≤ ∑ u ∈ T, ((#T : ℝ) - 1) := by
        refine sum_le_sum fun u hu => ?_
        calc
          _ ≤ ∑ v ∈ T, ((1 : ℝ) - if v = u then 1 else 0) := by
            refine sum_le_sum fun v _ => ?_
            by_cases hv : v = u
            · subst v; simp [conflict]
            · rw [ite_eq_right hv]; unfold conflict; split_ifs <;> norm_num
          _ = _ := by simp [sum_sub_distrib, hu]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_cases hk : #T ≤ 3
  · have hk' : (#T : ℝ) ≤ 3 := by exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ (7 - 2*(#T : ℝ))/6)).trans ?_
    generalize #T = k at hk ⊢
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num
  · have hk' : (4 : ℝ) ≤ #T := by exact_mod_cast (show 4 ≤ #T by omega)
    exact (mul_nonpos_of_nonneg_of_nonpos hp (by linarith)).trans zero_le_one

theorem score_zero {x : ∀ i, Option (L i)} (h : Compatible (stage G F F) x) :
    score G F x = 0 := by
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  unfold conflict chosen
  split_ifs with hc hx hy
  · exact (h u.1 v.1 hc.1.symm u.2 hx v.2 hy ⟨hc.2, Or.inl ⟨hu, hv⟩⟩).elim
  all_goals ring

theorem picked_update (F : Finset (Σ r, L r)) (x : ∀ i, Option (L i)) (u : Σ r, L r) :
    picked F (update x u.1 (some u.2)) ≤ picked F x + 1 := by
  unfold picked
  calc
    _ ≤ ∑ v ∈ F, (chosen v x + if v = u then 1 else 0) := by
      refine sum_le_sum fun v _ => ?_
      obtain ⟨j, a⟩ := u
      obtain ⟨k, b⟩ := v
      by_cases hk : k = j
      · subst k
        by_cases hab : a = b
        · subst b; simp [chosen]; split_ifs <;> norm_num
        · simp [chosen, hab, Ne.symm hab]; split_ifs <;> norm_num
      · simp [chosen, hk]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq']
      split_ifs <;> linarith

variable [Fintype R] [∀ i, Fintype (L i)]

theorem total_sum_plain {ι : Type*} (s : Finset ι) (f : ι → (∀ i, Option (L i)) → ℝ) :
    total G m z A (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, total G m z A (f i) := by
  simp only [total, mul_sum]
  exact sum_comm

theorem total_picked_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i)
    (hF : ∑ u ∈ F, m u ≤ 1) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ k ∈ A, FreeLabel.count G m z (A.erase k) ≤ l * FreeLabel.count G m z A) :
    total G m z A (picked F) ≤ l * FreeLabel.count G m z A := by
  have h0 : 0 ≤ FreeLabel.count G m z A := total_nonneg hm hz fun _ => zero_le_one
  change total G m z A (fun x => ∑ u ∈ F, chosen u x) ≤ _
  rw [total_sum_plain]
  calc
    _ ≤ ∑ u ∈ F, m u * (l * FreeLabel.count G m z A) := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : u.1 ∈ A
      · exact (total_chosen_le hm hz hu).trans (mul_le_mul_of_nonneg_left (hl _ hu) (hm u))
      · rw [total_chosen_of_notMem hu]
        exact mul_nonneg (hm _) (mul_nonneg hl0 h0)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (mul_nonneg hl0 h0) hF

theorem total_score_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i) :
    total (strip G ↑F) m z A (score G F) ≤
      FreeLabel.count (strip G ↑F) m z A - FreeLabel.count (stage G F F) m z A := by
  simp only [FreeLabel.count, total, mul_one, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hp := prod_factor_nonneg (A := A) hm hz x
  by_cases hs : Compatible (stage G F F) x
  · have he : Compatible (strip G ↑F) x :=
      fun r s hrs a ha b hb h => hs r s hrs a ha b hb ⟨h.1, Or.inr h.2⟩
    rw [ite_eq_left hs, ite_eq_left he, score_zero hs]
    simp
  · rw [ite_eq_right hs, sub_zero]
    exact mul_le_of_le_one_right (by split_ifs; exacts [hp, le_rfl]) (score_le_one _ _ _)

/-- After fixing two distinct rows, the expected additional mark count
is at most l. The statement uses unnormalized sums throughout. -/
theorem total_pair_ge (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i)
    (hF : ∑ u ∈ F, m u ≤ 1) {l q : ℝ} (hl0 : 0 ≤ l) (hq0 : 0 ≤ q)
    (hcost : 0 ≤ 1/2-l/3)
    (hl : ∀ C : Finset R, ∀ k ∈ C, FreeLabel.count (strip G ↑F) m z (C.erase k) ≤
      l * FreeLabel.count (strip G ↑F) m z C)
    (hq : ∀ C : Finset R, ∀ k ∈ C, q * FreeLabel.count (strip G ↑F) m z C ≤
      FreeLabel.count (strip G ↑F) m z (C.erase k))
    {u v : Σ r, L r} (hu : u ∈ F) (hv : v ∈ F) (huA : u.1 ∈ A)
    (hvA : v.1 ∈ A) (hne : v.1 ≠ u.1) :
    m u * (m v * ((1/2-l/3) * (q^2 * FreeLabel.count (strip G ↑F) m z A))) ≤
      total (strip G ↑F) m z A
        (fun x => chosen u x * (chosen v x * ((7 - 2*picked F x)/6))) := by
  let J := strip G (F : Set (Σ r, L r))
  have free (w : Σ r, L r) (hw : w ∈ F) (x : ∀ i, Option (L i)) : Free J x w :=
    fun _ _ _ _ h => h.2.1 hw
  have hv' := mem_erase.mpr ⟨hne, hvA⟩
  have ch (x : ∀ i, Option (L i)) : chosen v (update x u.1 (some u.2)) = chosen v x := by
    simp [chosen, hne]
  rw [total_chosen_mul huA]
  simp only [show ∀ x, Free (strip G ↑F) x u from free u hu, ite_true, ch]
  rw [total_chosen_mul hv']
  simp only [show ∀ x, Free (strip G ↑F) x v from free v hv, ite_true]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hm v)) (hm u)
  set C := (A.erase u.1).erase v.1
  have hq2 : q^2 * FreeLabel.count J m z A ≤ FreeLabel.count J m z C := by
    rw [sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hq A _ huA) hq0).trans (hq _ _ hv')
  refine (mul_le_mul_of_nonneg_left hq2 hcost).trans ?_
  have hmean := total_picked_le hm hz hF hl0 (hl C)
  have he : total J m z C (fun x => 1/2 - picked F x/3) =
      FreeLabel.count J m z C / 2 - total J m z C (picked F) / 3 := by
    simp only [FreeLabel.count, total, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  apply le_trans _ (total_mono (f := fun x => 1/2 - picked F x/3) hm hz ?_)
  · rw [he]; change total J m z C _ ≤ _ at hmean
    linarith
  · intro x
    linarith only [picked_update F x v, picked_update F (update x v.1 (some v.2)) u]

theorem inside_stage (hm : ∀ v, 0 ≤ m v) (hz : ∀ i, 0 ≤ z i)
    (hF : ∑ u ∈ F, m u ≤ 1) (hA : ∀ u ∈ F, u.1 ∈ A)
    {l q : ℝ} (hl0 : 0 ≤ l) (hq0 : 0 ≤ q) (hcost : 0 ≤ 1/2-l/3)
    (hl : ∀ C : Finset R, ∀ k ∈ C, FreeLabel.count (strip G ↑F) m z (C.erase k) ≤
      l * FreeLabel.count (strip G ↑F) m z C)
    (hq : ∀ C : Finset R, ∀ k ∈ C, q * FreeLabel.count (strip G ↑F) m z C ≤
      FreeLabel.count (strip G ↑F) m z (C.erase k)) :
    q^2 * (1/2-l/3) * (∑ u ∈ F, m u * inside G m F u) * FreeLabel.count G m z A ≤
      FreeLabel.count (strip G ↑F) m z A - FreeLabel.count (stage G F F) m z A := by
  have hpos : 0 ≤ ∑ u ∈ F, m u * inside G m F u :=
    sum_nonneg fun u _ => mul_nonneg (hm u)
      (sum_nonneg fun v _ => mul_nonneg (conflict_nonneg u v) (hm v))
  refine (mul_le_mul_of_nonneg_left (count_le_strip hm hz (G := G) ↑F)
    (mul_nonneg (mul_nonneg (sq_nonneg q) hcost) hpos)).trans ?_
  refine le_trans ?_ (total_score_le hm hz)
  unfold score
  rw [total_sum_plain, mul_sum, sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [total_sum_plain]
  unfold inside
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun v hv => ?_
  rw [total_const_mul]
  by_cases hc : v.1 ≠ u.1 ∧ G.Adj u v
  · rw [conflict, ite_eq_left hc, one_mul, one_mul]
    refine le_trans (le_of_eq ?_) (total_pair_ge hm hz hF hl0 hq0 hcost hl hq hu hv
      (hA u hu) (hA v hv) hc.1)
    ring
  · simp [conflict, hc]

end Weight.Sharp
