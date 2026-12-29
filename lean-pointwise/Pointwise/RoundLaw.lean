import Pointwise.RoundLoc

/-!
# One round: the bounds (a) to (d) of Lemma 2.6

`cond R.p R.B t` is the law conditional on none of the events in `t`. The lower bounds hold for
every set `t` of events. `survive` is the reason for (c): it counts only the causes outside a
given set `T` of rows, and its error is linear in the number of rows.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

namespace Rd
variable (R : Rd ι α)

/-- the events that involve a variable -/
lemma sum_touch (v : ι ⊕ (ι × α)) (f : K ι α → ℝ) :
    ∑ k with ¬ Disjoint (R.vb k) {v}, f k = ∑ k, ind (R.inv' k v) * f k := by
  rw [sum_filter_ind]
  refine sum_congr rfl fun k _ => ?_
  rw [disjoint_singleton_right, not_not, R.mem_vb]

/-- (b), the lower bound -/
lemma pick_lower (t : Finset (K ι α)) {r : ι} {a : α} (ha : a ∈ R.Λ r) :
    (R.ε - 5 * R.ε ^ 2) / R.c r ≤ (cond R.p R.B t).E fun ω => ind (ω (.inl r) = some a) := by
  obtain ⟨ρ, hρ, h⟩ := R.loc.lower t (A := {.inl r}) (f := fun ω => ind (ω (.inl r) = some a))
    (fun _ => ind_nonneg _) (dep_single _ fun o => ind (o = some a))
  rw [Law.pi_E_single R.p (.inl r) fun o => ind (o = some a), R.p_some ha, R.sum_touch,
    Fintype.sum_sum_type] at h
  have c0 := R.c0 ha
  -- conflicts
  have h1 : ∑ u, ind (R.inv' (.inl u) (.inl r))
      * ρ.E (fun ω => ind (ω (.inl r) = some a) * ind (R.B (.inl u) ω))
      ≤ 4 * R.ε ^ 2 / R.c r := by
    set b := 2 * (R.ε / R.c r) * (R.ε / R.L) with hb
    have b0 : 0 ≤ b := mul_nonneg (mul_nonneg zero_le_two (R.rate0 r)) (div_nonneg R.ε0.le R.L0.le)
    have h2 : ∀ u : (ι × α) × (ι × α), ind (R.inv' (.inl u) (.inl r))
        * ρ.E (fun ω => ind (ω (.inl r) = some a) * ind (R.B (.inl u) ω))
        ≤ (ind (u.1 = (r, a)) * ind (R.cf u.1 u.2)
          + ind (u.2 = (r, a)) * ind (R.cf u.1 u.2)) * b := by
      rintro ⟨u, v⟩
      have n1 := ind_nonneg (u = (r, a))
      have n2 := ind_nonneg (v = (r, a))
      by_cases hc : R.cf u v
      · by_cases hi : R.inv' (.inl (u, v)) (.inl r)
        · rw [ind_true hi, one_mul, ind_true hc, mul_one, mul_one]
          have h3 : ρ.E (fun ω => ind (ω (.inl r) = some a) * ind (R.B (.inl (u, v)) ω))
              ≤ ρ.E (fun ω => ind (R.B (.inl (u, v)) ω)) :=
            ρ.E_mono fun ω => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)
          have h4 := h3.trans (conf_dom hρ hc)
          rcases hi.2 with h' | h'
          · have hr : r = u.1 := Sum.inl_injective h'
            by_cases hu : u = (r, a)
            · rw [ind_true hu]
              have h5 : 2 * (R.ε / R.c u.1) * (R.ε / R.c v.1) ≤ b := by
                rw [hb, ← hr]
                exact mul_le_mul_of_nonneg_left (R.rate_le hc.2.1)
                  (mul_nonneg zero_le_two (R.rate0 r))
              nlinarith [mul_nonneg n2 b0]
            · have h5 : ∀ ω : ι ⊕ (ι × α) → Option α,
                  ind (ω (.inl r) = some a) * ind (R.B (.inl (u, v)) ω) = 0 := fun ω => by
                rw [← ind_and]
                refine ind_false fun h6 => hu ?_
                have h7 := h6.2.2.1
                change ω (.inl u.1) = some u.2 at h7
                rw [← hr, h6.1] at h7
                exact Prod.ext hr.symm (Option.some_inj.1 h7).symm
              simp only [h5]
              rw [Law.E_const]
              exact mul_nonneg (add_nonneg n1 n2) b0
          · have hr : r = v.1 := Sum.inl_injective h'
            by_cases hv : v = (r, a)
            · rw [ind_true hv]
              have h5 : 2 * (R.ε / R.c u.1) * (R.ε / R.c v.1) ≤ b := by
                rw [hb, ← hr]
                have := mul_le_mul_of_nonneg_left (R.rate_le hc.1)
                  (mul_nonneg zero_le_two (R.rate0 r))
                linarith
              nlinarith [mul_nonneg n1 b0]
            · have h5 : ∀ ω : ι ⊕ (ι × α) → Option α,
                  ind (ω (.inl r) = some a) * ind (R.B (.inl (u, v)) ω) = 0 := fun ω => by
                rw [← ind_and]
                refine ind_false fun h6 => hv ?_
                have h7 := h6.2.2.2
                change ω (.inl v.1) = some v.2 at h7
                rw [← hr, h6.1] at h7
                exact Prod.ext hr.symm (Option.some_inj.1 h7).symm
              simp only [h5]
              rw [Law.E_const]
              exact mul_nonneg (add_nonneg n1 n2) b0
        · rw [ind_false hi, zero_mul]
          exact mul_nonneg (add_nonneg (mul_nonneg n1 (ind_nonneg _))
            (mul_nonneg n2 (ind_nonneg _))) b0
      · have : ¬ R.inv' (.inl (u, v)) (.inl r) := fun h => hc h.1
        rw [ind_false this, zero_mul, ind_false hc]; simp
    refine (sum_le_sum fun u _ => h2 u).trans ?_
    rw [← sum_mul, sum_add_distrib]
    have h3 : ∑ u : (ι × α) × (ι × α), ind (u.1 = (r, a)) * ind (R.cf u.1 u.2) ≤ R.D' := by
      refine le_trans (le_of_eq ?_) (R.inv.deg (r, a))
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum]
      exact sum_ind_eq (r, a) fun u => ∑ v, ind (R.cf u v)
    have h4 : ∑ u : (ι × α) × (ι × α), ind (u.2 = (r, a)) * ind (R.cf u.1 u.2) ≤ R.D' := by
      refine le_trans (le_of_eq ?_) (R.inv.deg (r, a))
      rw [Fintype.sum_prod_type_right]
      simp only [← mul_sum]
      refine (sum_ind_eq (r, a) fun u => ∑ v, ind (R.cf v u)).trans ?_
      exact sum_congr rfl fun v _ => ind_congr conf_comm
    calc _ ≤ (R.D' + R.D') * b := mul_le_mul_of_nonneg_right (add_le_add h3 h4) b0
      _ = 4 * (R.ε / R.c r) * R.x := by rw [hb]; unfold x; ring
      _ ≤ 4 * (R.ε / R.c r) * R.ε :=
          mul_le_mul_of_nonneg_left R.x_le (mul_nonneg (by norm_num) (R.rate0 r))
      _ = _ := by ring
  -- deviations
  have h2 : ∑ k, ind (R.inv' (.inr k) (.inl r))
      * ρ.E (fun ω => ind (ω (.inl r) = some a) * ind (R.B (.inr k) ω)) ≤ R.ε ^ 2 / R.c r := by
    have h3 : ∀ k, ind (R.inv' (.inr k) (.inl r))
        * ρ.E (fun ω => ind (ω (.inl r) = some a) * ind (R.B (.inr k) ω))
        ≤ ind (R.inv' (.inr k) (.inl r)) * R.y := fun k => by
      refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
      exact (ρ.E_mono fun ω => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)).trans
        (R.loc.hx ρ hρ (.inr k))
    refine (sum_le_sum fun k _ => h3 k).trans ?_
    rw [← sum_mul, le_div_iff₀ c0]
    have h4 := mul_le_mul_of_nonneg_right (R.count_row r) R.y0
    have h5 : R.c r ≤ 3 * R.D := R.inv.up r
    have h6 : 0 ≤ 18 * R.D ^ 2 * R.y := by have := R.y0; have := R.D0'; positivity
    calc _ ≤ 18 * R.D ^ 2 * R.y * (3 * R.D) := mul_le_mul h4 h5 c0.le h6
      _ = 54 * R.D ^ 3 * R.y := by ring
      _ ≤ _ := R.y_small
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left (add_le_add h1 h2) _).trans h)
  ring

lemma coin_lower (t : Finset (K ι α)) (u : ι × α) (hu : u.2 ∈ R.Λ u.1) :
    R.θ u - R.ε ^ 2 ≤ (cond R.p R.B t).E fun ω => ind (R.kl u (.inr u) (ω (.inr u))) := by
  obtain ⟨ρ, hρ, h⟩ := R.loc.lower t (A := {.inr u})
    (f := fun ω => ind (R.kl u (.inr u) (ω (.inr u)))) (fun _ => ind_nonneg _)
    (dep_single _ fun o => ind (R.kl u (.inr u) o))
  have e : (Law.pi R.p).E (fun ω => ind (R.kl u (.inr u) (ω (.inr u)))) = R.θ u := by
    rw [Law.pi_E_single R.p (.inr u) fun o => ind (R.kl u (.inr u) o)]
    have := R.Kp_coin hu u
    rwa [ind_true rfl, one_mul] at this
  rw [e, R.sum_touch, Fintype.sum_sum_type] at h
  have h1 : ∑ k, ind (R.inv' (.inl k) (.inr u))
      * ρ.E (fun ω => ind (R.kl u (.inr u) (ω (.inr u))) * ind (R.B (.inl k) ω)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [ind_false, zero_mul]
    intro h; rcases h.2 with h | h <;> cases h
  have h2 : ∑ k, ind (R.inv' (.inr k) (.inr u))
      * ρ.E (fun ω => ind (R.kl u (.inr u) (ω (.inr u))) * ind (R.B (.inr k) ω)) ≤ R.ε ^ 2 := by
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      ((ρ.E_mono fun ω => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)).trans
        (R.loc.hx ρ hρ (.inr k))) (ind_nonneg _)).trans ?_
    change ∑ k, ind (R.inv' (.inr k) (.inr u)) * R.y ≤ _
    rw [← sum_mul]
    have := mul_le_mul_of_nonneg_right (R.count_coin u) R.y0
    linarith [R.y_small1]
  linarith

/-- the label `u` is not killed by a variable outside the rows in `T` -/
def uk (T : Finset ι) (u : ι × α) (ω : ι ⊕ (ι × α) → Option α) : Prop :=
  ∀ v, v ∉ rv T → ¬ R.kl u v (ω v)

lemma kl_sum (u : ι × α) (r : ι) (o : Option α) :
    ind (R.kl u (.inl r) o) = ∑ b, ind (R.cf u (r, b)) * ind (o = some b) := by
  rcases o with _ | a
  · rw [ind_false (R.kl_none u r)]
    exact (sum_eq_zero fun b _ => by
      rw [ind_false (show ¬ ((none : Option α) = some b) by simp), mul_zero]).symm
  · rw [ind_congr (R.kl_some u r a), ← sum_ind_eq a fun b => ind (R.cf u (r, b))]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_comm]; congr 1
    exact ind_congr ⟨fun h => by rw [h], fun h => (Option.some_inj.1 h).symm⟩

/-- **Survival.** At most `1 - x + (|T| + 8) ε²`. -/
theorem survive (t : Finset (K ι α)) (T : Finset ι) {u : ι × α} (hu : u.2 ∈ R.Λ u.1) :
    (cond R.p R.B t).E (fun ω => ind (R.uk T u ω)) ≤ 1 - R.x + (#T + 8) * R.ε ^ 2 := by
  set ν := cond R.p R.B t with hν
  have dom : Dom R.p R.q ν := R.loc.dom t
  let W : Finset (ι ⊕ (ι × α)) := univ.filter fun v => v ∉ rv T
  let N : ι ⊕ (ι × α) → (ι ⊕ (ι × α) → Option α) → ℝ := fun v ω => ind (R.kl u v (ω v))
  have N0 : ∀ v ω, 0 ≤ N v ω := fun _ _ => ind_nonneg _
  have ε20 := sq_nonneg R.ε
  -- the square
  have h1 : ν.E (fun ω => ind (R.uk T u ω)) ≤ ν.E fun ω => (1 - ∑ v ∈ W, N v ω) ^ 2 := by
    refine ν.E_mono fun ω => ?_
    by_cases h : R.uk T u ω
    · have : ∑ v ∈ W, N v ω = 0 := sum_eq_zero fun v hv => ind_false (h v (mem_filter.1 hv).2)
      rw [ind_true h, this]; norm_num
    · rw [ind_false h]; exact sq_nonneg _
  -- second moments
  have h2 : ν.E (fun ω => (∑ v ∈ W, N v ω) ^ 2) ≤ ν.E (fun ω => ∑ v ∈ W, N v ω) + 2 * R.ε ^ 2 := by
    have e : (fun ω => (∑ v ∈ W, N v ω) ^ 2) = fun ω => ∑ v ∈ W, ∑ w ∈ W, N v ω * N w ω := by
      funext ω; rw [pow_two, sum_mul_sum]
    rw [e, Law.E_sum, Law.E_sum]
    have h3 : ∀ v ∈ W, ν.E (fun ω => ∑ w ∈ W, N v ω * N w ω)
        ≤ ν.E (N v) + ∑ w, 2 * (R.Kp u v * R.Kp u w) := fun v hv => by
      rw [Law.E_sum]
      have h4 : ∀ w ∈ W, ν.E (fun ω => N v ω * N w ω)
          ≤ ind (w = v) * ν.E (N w) + 2 * (R.Kp u v * R.Kp u w) := fun w _ => by
        have k0 : 0 ≤ 2 * (R.Kp u v * R.Kp u w) :=
          mul_nonneg zero_le_two (mul_nonneg (R.Kp0 u v) (R.Kp0 u w))
        by_cases hw : w = v
        · subst hw
          rw [ind_true rfl, one_mul]
          have : ν.E (fun ω => N w ω * N w ω) ≤ ν.E (N w) :=
            ν.E_mono fun ω => mul_le_of_le_one_left (N0 w ω) (ind_le_one _)
          linarith
        · rw [ind_false hw, zero_mul, zero_add]
          have h5 := dom {v, w} (fun ω => N v ω * N w ω) (fun ω => mul_nonneg (N0 v ω) (N0 w ω))
            (Dep.mul ((dep_single v fun o => ind (R.kl u v o)).mono (by simp))
              ((dep_single w fun o => ind (R.kl u w o)).mono (by simp)))
          have h6 : (Law.pi R.p).E (fun ω => N v ω * N w ω) = R.Kp u v * R.Kp u w := by
            rw [Law.E_indep R.p (A := {v}) (B := {w}) (by simpa using Ne.symm hw)
              (dep_single v fun o => ind (R.kl u v o)) (dep_single w fun o => ind (R.kl u w o))]
            exact congrArg₂ (· * ·) (Law.pi_E_single R.p v fun o => ind (R.kl u v o))
              (Law.pi_E_single R.p w fun o => ind (R.kl u w o))
          rw [h6, card_pair (Ne.symm hw)] at h5
          exact h5.trans (mul_le_mul_of_nonneg_right R.q2 (mul_nonneg (R.Kp0 u v) (R.Kp0 u w)))
      refine (sum_le_sum h4).trans ?_
      rw [sum_add_distrib]
      refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        mul_nonneg zero_le_two (mul_nonneg (R.Kp0 u v) (R.Kp0 u w)))
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun w _ _ =>
        mul_nonneg (ind_nonneg _) (ν.E_nonneg (N0 w))).trans_eq ?_
      exact sum_ind_eq v fun w => ν.E (N w)
    refine (sum_le_sum h3).trans ?_
    rw [sum_add_distrib]
    refine add_le_add_right ?_ _
    have h5 : ∑ v ∈ W, ∑ w, 2 * (R.Kp u v * R.Kp u w) ≤ ∑ v, ∑ w, 2 * (R.Kp u v * R.Kp u w) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => sum_nonneg fun w _ =>
        mul_nonneg zero_le_two (mul_nonneg (R.Kp0 u v) (R.Kp0 u w))
    refine h5.trans ?_
    simp only [← mul_sum]
    rw [← sum_mul, R.sum_Kp hu]
    nlinarith [R.x_le, R.x0, R.ε0]
  -- first moments
  have h3 : R.x - (#T + 6) * R.ε ^ 2 ≤ ν.E fun ω => ∑ v ∈ W, N v ω := by
    rw [Law.E_sum]
    let err : ι ⊕ (ι × α) → ℝ := Sum.elim (fun r => ldeg R.G R.Λ u r * (5 * R.ε ^ 2 / R.L))
      fun w => ind (w = u) * R.ε ^ 2
    have e0 : ∀ v, 0 ≤ err v := fun v => by
      rcases v with r | w
      · exact mul_nonneg (ldeg_nonneg _ _) (div_nonneg (by linarith) R.L0.le)
      · exact mul_nonneg (ind_nonneg _) ε20
    have h4 : ∀ v, R.Kp u v - err v ≤ ν.E (N v) := fun v => by
      rcases v with r | w
      · have e : N (.inl r) = fun ω => ∑ b, ind (R.cf u (r, b)) * ind (ω (.inl r) = some b) :=
          funext fun ω => R.kl_sum u r _
        rw [e, Law.E_sum, R.Kp_row]
        change _ - ldeg R.G R.Λ u r * _ ≤ _
        rw [← mul_sub]
        unfold Pointwise.ldeg
        rw [sum_mul]
        refine sum_le_sum fun b _ => ?_
        rw [Law.E_smul]
        by_cases hc : R.cf u (r, b)
        · refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          refine le_trans ?_ (R.pick_lower t hc.2.1)
          rw [sub_div]
          exact sub_le_sub_left (div_le_div_of_nonneg_left (by linarith) R.L0 (R.low hc.2.1)) _
        · rw [ind_false hc, ind_false (show ¬ conf R.G R.Λ u (r, b) from hc), zero_mul, zero_mul]
      · rw [R.Kp_coin hu]
        change ind (w = u) * R.θ u - ind (w = u) * R.ε ^ 2 ≤ _
        by_cases hw : w = u
        · subst hw
          rw [ind_true rfl, one_mul, one_mul]
          exact R.coin_lower t w hu
        · rw [ind_false hw, zero_mul, zero_mul, sub_zero]
          exact ν.E_nonneg (N0 _)
    have h5 : ∑ v, err v ≤ 6 * R.ε ^ 2 := by
      rw [Fintype.sum_sum_type]
      change ∑ r, ldeg R.G R.Λ u r * (5 * R.ε ^ 2 / R.L) + ∑ w, ind (w = u) * R.ε ^ 2 ≤ _
      rw [← sum_mul, ← deg_eq, sum_ind_eq u fun _ => R.ε ^ 2]
      have h6 : deg R.G R.Λ u * (5 * R.ε ^ 2 / R.L) ≤ R.L * (5 * R.ε ^ 2 / R.L) :=
        mul_le_mul_of_nonneg_right ((R.inv.deg u).trans R.DL)
          (div_nonneg (by linarith) R.L0.le)
      rw [mul_div_cancel₀ _ R.L0.ne'] at h6
      linarith
    have h6 : ∑ v, ind (v ∈ rv T) * R.Kp u v ≤ #T * R.ε ^ 2 := by
      rw [Fintype.sum_sum_type]
      have h7 : ∑ w, ind (Sum.inr w ∈ rv (α := α) T) * R.Kp u (.inr w) = 0 :=
        sum_eq_zero fun w _ => by rw [ind_false (by simp [rv]), zero_mul]
      rw [h7, add_zero]
      calc _ ≤ ∑ r, ind (r ∈ T) * R.ε ^ 2 := by
            refine sum_le_sum fun r _ => ?_
            rw [ind_congr mem_rv]
            refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
            rw [R.Kp_row]
            by_cases hc : ∃ b, R.cf u (r, b)
            · obtain ⟨b, hb⟩ := hc
              calc _ ≤ R.s * (R.ε / R.L) := mul_le_mul (R.inv.loc u r) (R.rate_le hb.2.1)
                    (R.rate0 r) R.s0.le
                _ ≤ R.ε * R.L * (R.ε / R.L) :=
                    mul_le_mul_of_nonneg_right R.sε (div_nonneg R.ε0.le R.L0.le)
                _ = _ := by have := R.L0; field_simp
            · rw [R.ldeg_zero hc, zero_mul]; exact ε20
        _ = _ := by
            rw [← sum_mul, sum_ind]; congr 3; ext; simp
    have h7 : ∑ v, (R.Kp u v - err v) - ∑ v, ind (v ∈ rv T) * R.Kp u v ≤ ∑ v ∈ W, ν.E (N v) := by
      rw [← sum_sub_distrib, sum_filter_ind]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ rv T
      · rw [ind_true hv, ind_false (not_not.2 hv)]; linarith [e0 v]
      · rw [ind_false hv, ind_true hv]; linarith [h4 v]
    rw [sum_sub_distrib, R.sum_Kp hu] at h7
    linarith
  have e : ν.E (fun ω => (1 - ∑ v ∈ W, N v ω) ^ 2) = 1 - 2 * ν.E (fun ω => ∑ v ∈ W, N v ω)
      + ν.E (fun ω => (∑ v ∈ W, N v ω) ^ 2) := by
    have : (fun ω => (1 - ∑ v ∈ W, N v ω) ^ 2) = fun ω => (1 - 2 * ∑ v ∈ W, N v ω)
        + (∑ v ∈ W, N v ω) ^ 2 := by funext ω; ring
    rw [this, Law.E_add, Law.E_sub, Law.E_const, Law.E_smul]
  linarith

end Rd
end
end Pointwise
