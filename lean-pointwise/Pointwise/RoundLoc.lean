import Pointwise.Round

/-!
# One round: the hypotheses of the local lemma

`Rd.loc` is condition (5) of the paper for the conflicts, the lists and the degrees.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

namespace Rd
variable (R : Rd ι α)

/-! ### Functions of the choices of some rows -/

/-- the variables of the rows in `S` -/
def rv (S : Finset ι) : Finset (ι ⊕ (ι × α)) := S.map Embedding.inl

lemma rv_card (S : Finset ι) : #(rv (α := α) S) = #S := card_map _
lemma mem_rv {S : Finset ι} {r : ι} : (Sum.inl r : ι ⊕ (ι × α)) ∈ rv S ↔ r ∈ S := by simp [rv]

lemma rows_E (S : Finset ι) (F : ι → Option α → ℝ) :
    (Law.pi R.p).E (fun ω => ∏ r ∈ S, F r (ω (.inl r))) = ∏ r ∈ S, (R.p (.inl r)).E (F r) := by
  have h := Law.pi_E_prod R.p (rv S) fun v o => v.elim (fun r => F r o) fun _ => 1
  unfold rv at h
  simp only [prod_map, Embedding.inl_apply, Sum.elim_inl] at h
  exact h

lemma rows_dep (S : Finset ι) (F : ι → Option α → ℝ) :
    Dep (rv S) fun ω : ι ⊕ (ι × α) → Option α => ∏ r ∈ S, F r (ω (.inl r)) := fun ω ω' h =>
  prod_congr rfl fun r hr => by rw [h _ (mem_rv.2 hr)]

variable {R} in
lemma rows_dom {ν : Law (ι ⊕ (ι × α) → Option α)} (h : Dom R.p R.q ν) (S : Finset ι)
    (F : ι → Option α → ℝ) (F0 : ∀ r o, 0 ≤ F r o) :
    ν.E (fun ω => ∏ r ∈ S, F r (ω (.inl r))) ≤ R.q ^ #S * ∏ r ∈ S, (R.p (.inl r)).E (F r) := by
  refine (h (rv S) _ (fun ω => prod_nonneg fun r _ => F0 r _) (rows_dep S F)).trans_eq ?_
  rw [rv_card, R.rows_E]

variable {R} in
/-- Both labels of a conflict are chosen. -/
lemma conf_dom {ν : Law (ι ⊕ (ι × α) → Option α)} (h : Dom R.p R.q ν) {u v : ι × α}
    (hc : R.cf u v) : ν.E (fun ω => ind (R.B (.inl (u, v)) ω))
      ≤ 2 * (R.ε / R.c u.1) * (R.ε / R.c v.1) := by
  have hne := R.cf_ne hc
  have h1 := rows_dom h {u.1, v.1} (fun r o => ind (o = if r = u.1 then some u.2 else some v.2))
    fun _ _ => ind_nonneg _
  rw [prod_pair hne, card_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, R.p_some hc.1,
    R.p_some hc.2.1] at h1
  refine le_trans (Law.E_mono _ fun ω => ?_) (h1.trans ?_)
  · rw [prod_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ← ind_and]
    exact ind_mono fun h => h.2
  · rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_right R.q2 (mul_nonneg (R.rate0 _) (R.rate0 _))

/-! ### The sums `Zi` and `Zj` -/

lemma s0 : 0 < R.s := by linarith [R.s1]

lemma Zi0 (r : ι) (v : ι ⊕ (ι × α)) (o : Option α) : 0 ≤ R.Zi r v o :=
  sum_nonneg fun _ _ => ind_nonneg _

lemma Zi_le (r : ι) (v : ι ⊕ (ι × α)) (o : Option α) : R.Zi r v o ≤ R.s := by
  unfold Zi
  rcases v with r' | w
  · rcases o with _ | b
    · rw [sum_eq_zero fun a _ => ind_false (R.kl_none (r, a) r')]; exact R.s0.le
    · refine le_trans (le_of_eq ?_) (R.inv.loc (r', b) r)
      exact sum_congr rfl fun a _ => ind_congr ((R.kl_some _ _ _).trans conf_comm)
  · refine le_trans (sum_le_sum fun a _ => (ind_mono fun h => ?_ :
      ind (R.kl (r, a) (.inr w) o) ≤ ind (a = w.2))) ?_
    · have : w = (r, a) := h.1
      rw [this]
    · have h := sum_ind_eq w.2 fun _ => (1 : ℝ)
      simp only [mul_one] at h
      rw [h]; exact R.s1

lemma Zi_mean (r : ι) : ∑ v, (R.p v).E (R.Zi r v) = R.c r * R.x := by
  have h1 : ∀ v, (R.p v).E (R.Zi r v) = ∑ a, R.Kp (r, a) v := fun v => by
    unfold Zi Kp; rw [Law.E_sum]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ a, ∑ v, R.Kp (r, a) v = ind (a ∈ R.Λ r) * R.x := fun a => by
    by_cases ha : a ∈ R.Λ r
    · rw [ind_true ha, one_mul]; exact R.sum_Kp (u := (r, a)) ha
    · rw [ind_false ha, zero_mul]
      refine sum_eq_zero fun v _ => ?_
      unfold Kp
      simp only [ind_false (R.kl_out (u := (r, a)) ha v _)]
      exact Law.E_const _ 0
  simp only [h2]
  rw [← sum_mul, R.sum_mem]

lemma Zj0 (u : ι × α) (v : ι ⊕ (ι × α)) (o : Option α) : 0 ≤ R.Zj u v o := by
  rcases v with r | w
  · exact mul_nonneg (ind_nonneg _) (ldeg_nonneg _ _)
  · exact le_rfl

lemma Zj_le (u : ι × α) (v : ι ⊕ (ι × α)) (o : Option α) : R.Zj u v o ≤ R.s := by
  rcases v with r | w
  · change ind _ * ldeg R.G R.Λ u r ≤ _
    refine le_trans ?_ (R.inv.loc u r)
    exact mul_le_of_le_one_left (ldeg_nonneg _ _) (ind_le_one _)
  · exact R.s0.le

lemma ldeg_zero {u : ι × α} {r : ι} (h : ¬ ∃ b, R.cf u (r, b)) : ldeg R.G R.Λ u r = 0 :=
  sum_eq_zero fun b _ => ind_false fun hc => h ⟨b, hc⟩

lemma Zj_mean (u : ι × α) : ∑ v, (R.p v).E (R.Zj u v) ≤ (1 - R.ε) * R.D' := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ w, (R.p (.inr w)).E (R.Zj u (.inr w)) = 0 :=
    sum_eq_zero fun w _ => Law.E_const _ 0
  have h2 : ∀ r, (R.p (.inl r)).E (R.Zj u (.inl r)) = (1 - R.ε) * ldeg R.G R.Λ u r := fun r => by
    have : R.Zj u (.inl r) = fun o => ind (o = none) * ldeg R.G R.Λ u r := rfl
    rw [this, Law.E_mul_const]
    by_cases h : ∃ b, R.cf u (r, b)
    · obtain ⟨b, hb⟩ := h
      rw [R.p_none hb.2.1]
    · rw [R.ldeg_zero h, mul_zero, mul_zero]
  simp only [h1, h2]
  rw [add_zero, ← mul_sum, ← deg_eq]
  exact mul_le_mul_of_nonneg_left (R.inv.deg u) (by linarith [R.ε1])

/-- Lemma 2.5 for a sum with mean at most `3 D`. -/
lemma tail_le {ν : Law (ι ⊕ (ι × α) → Option α)} (h : Dom R.p R.q ν)
    (Z : ι ⊕ (ι × α) → Option α → ℝ) (Z0 : ∀ v o, 0 ≤ Z v o) (Zs : ∀ v o, Z v o ≤ R.s) {μ : ℝ}
    (hμ : ∑ v, (R.p v).E (Z v) ≤ μ) (h3 : μ ≤ 3 * R.D) :
    ν.E (fun ω => ind (μ + R.lam ≤ ∑ v, Z v (ω v))) ≤ R.y := by
  have hε := R.ε3
  have h0 := sq_nonneg R.ε
  refine (h.tail (zero_le_one.trans R.q1) Z (τ := R.ε ^ 2) (ϑ := 102 * R.ε ^ 2) R.lam R.s0 Z0 Zs hμ
    h0 (by linarith) (by nlinarith [R.q_le])).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have h1 : R.ε ^ 2 * R.D ≤ R.lam - 102 * R.ε ^ 2 * μ := by
    unfold lam
    nlinarith [mul_le_mul_of_nonneg_left h3 h0, mul_nonneg h0 R.D0'.le]
  calc R.ε ^ 4 * R.D / R.s = R.ε ^ 2 / R.s * (R.ε ^ 2 * R.D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg h0 R.s0.le)

lemma B_dep (k : K ι α) (ω ω' : ι ⊕ (ι × α) → Option α) (h : ∀ v ∈ R.vb k, ω v = ω' v) :
    R.B k ω ↔ R.B k ω' := by
  rcases k with u | r | u
  · refine and_congr_right fun hc => ?_
    rw [h (.inl u.1.1) (R.mem_vb.2 ⟨hc, Or.inl rfl⟩), h (.inl u.2.1) (R.mem_vb.2 ⟨hc, Or.inr rfl⟩)]
  · have : ∑ v, R.Zi r v (ω v) = ∑ v, R.Zi r v (ω' v) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : R.inv' (.inr (.inl r)) v
      · rw [h v (R.mem_vb.2 hv)]
      · have h0 : ∀ o, R.Zi r v o = 0 := fun o => by
          refine sum_eq_zero fun a _ => ind_false fun hk => hv ?_
          rcases v with r' | w
          · obtain ⟨b, _, hc⟩ := hk; exact ⟨a, b, hc⟩
          · change w.1 = r
            rw [show w = (r, a) from hk.1]
        rw [h0, h0]
    change _ ≤ _ ↔ _ ≤ _
    rw [this]
  · have : ∑ v, R.Zj u v (ω v) = ∑ v, R.Zj u v (ω' v) := by
      refine sum_congr rfl fun v _ => ?_
      rcases v with r | w
      · by_cases hv : ∃ b, R.cf u (r, b)
        · rw [h (.inl r) (R.mem_vb.2 (show R.inv' (.inr (.inr u)) (.inl r) from hv))]
        · change ind _ * ldeg R.G R.Λ u r = ind _ * ldeg R.G R.Λ u r
          rw [R.ldeg_zero hv, mul_zero, mul_zero]
      · rfl
    change _ ≤ _ ↔ _ ≤ _
    rw [this]

/-- **Condition (5) of the paper.** -/
theorem loc : Loc R.p R.q R.B R.vb R.xx where
  dep := R.B_dep
  x0 := R.xx0
  x1 k := (R.xx1 k).trans_lt (by norm_num)
  q1 := R.q1
  hq v := by
    refine (prod_le_of_sum _ (fun k _ => R.xx0 k) (fun k _ => R.xx1 k) (R.sum_xx v)).trans_eq ?_
    unfold q; congr 1; ring
  hx ν hν k := by
    rcases k with ⟨u, v⟩ | r | u
    · change _ ≤ 2 * (R.ε / R.L) ^ 2
      by_cases hc : R.cf u v
      · refine (conf_dom hν hc).trans ?_
        have h1 := R.rate_le hc.1
        have h2 := R.rate_le hc.2.1
        have h3 := mul_le_mul h1 h2 (R.rate0 _) (div_nonneg R.ε0.le R.L0.le)
        rw [pow_two, mul_assoc]; linarith
      · have : ∀ ω, ind (R.B (.inl (u, v)) ω) = 0 := fun ω => ind_false fun h => hc h.1
        simp only [this]
        rw [Law.E_const]; positivity
    · refine R.tail_le hν (R.Zi r) (R.Zi0 r) (R.Zi_le r) (R.Zi_mean r).le ?_
      have h1 : R.c r ≤ 3 * R.D := R.inv.up r
      have h2 : R.x ≤ 1 := by linarith [R.x_le, R.ε1]
      have h3 : 0 ≤ R.c r := Nat.cast_nonneg _
      nlinarith [R.x0, R.D0']
    · refine R.tail_le hν (R.Zj u) (R.Zj0 u) (R.Zj_le u) (R.Zj_mean u) ?_
      nlinarith [R.D0, R.DL, R.LU, R.ε0, R.ε1]

end Rd
end
end Pointwise
