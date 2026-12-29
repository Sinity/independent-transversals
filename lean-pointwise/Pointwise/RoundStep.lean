import Pointwise.RoundSol

/-!
# The recursion for one round

`Rd.step`: from laws for all states after the round to a law for the state before it.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- the numbers in the lower bound for single labels -/
lemma low_num {ε x lam c e q : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 1000) (x0 : 0 ≤ x) (x1 : x ≤ ε)
    (c0 : 0 < c) (lam0 : 0 ≤ lam) (lam1 : lam ≤ 800 * ε ^ 2 * c) (q1 : q ≤ 1 + 51 * ε ^ 2)
    (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    (1 - (e + 1000 * ε ^ 2)) / c ≤ (ε - 5 * ε ^ 2) / c + (1 - e)
      * ((1 - q * ε - q * x) / (c * (1 - x) - lam)
        - (c * (1 - x + 8 * ε ^ 2) - (c * (1 - x) - lam)) / (c * (1 - x) - lam) ^ 2) := by
  have ε2 : ε ^ 2 ≤ 1 / 1000 * ε := by nlinarith
  have ε20 := sq_nonneg ε
  set l := lam / c with hl
  have l0 : 0 ≤ l := div_nonneg lam0 c0.le
  have l1 : l ≤ 800 * ε ^ 2 := by rw [hl, div_le_iff₀ c0]; exact lam1
  have hlam : lam = c * l := by rw [hl]; field_simp
  set u := 1 - x - l with hu
  have u0 : 499 / 500 ≤ u := by rw [hu]; linarith
  have u1 : u ≤ 1 - x := by linarith
  have eu : c * (1 - x) - lam = c * u := by rw [hlam, hu]; ring
  rw [eu]
  have e2 : c * (1 - x + 8 * ε ^ 2) - c * u = c * (8 * ε ^ 2 + l) := by rw [hu]; ring
  rw [e2]
  have u0' : 0 < u := by linarith
  have h1 : 1 - ε - 3 * ε ^ 2 ≤ (1 - q * ε - q * x) / u := by
    rw [le_div_iff₀ u0']
    have a1 : (1 - ε - 3 * ε ^ 2) * u ≤ (1 - ε - 3 * ε ^ 2) * (1 - x) :=
      mul_le_mul_of_nonneg_left u1 (by linarith)
    have a2 : q * ε + q * x ≤ (1 + 51 * ε ^ 2) * (ε + x) := by nlinarith
    have a3 : 51 * ε ^ 2 * (ε + x) ≤ ε ^ 2 := by
      have : ε + x ≤ 2 / 1000 := by linarith
      nlinarith
    nlinarith [mul_nonneg ε0.le x0, mul_le_mul_of_nonneg_left x1 ε0.le, mul_nonneg ε20 x0]
  have h2 : (8 * ε ^ 2 + l) / u ^ 2 ≤ 820 * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 99 / 100 ≤ u ^ 2 := by nlinarith
    nlinarith
  have h3 : (1 - e) * (1 - ε - 823 * ε ^ 2)
      ≤ (1 - e) * ((1 - q * ε - q * x) / u - (8 * ε ^ 2 + l) / u ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (ε - 5 * ε ^ 2) / c + (1 - e) * ((1 - q * ε - q * x) / (c * u)
      - c * (8 * ε ^ 2 + l) / (c * u) ^ 2)
      = (ε - 5 * ε ^ 2 + (1 - e) * ((1 - q * ε - q * x) / u - (8 * ε ^ 2 + l) / u ^ 2)) / c := by
    field_simp
  rw [h4]
  refine div_le_div_of_nonneg_right ?_ c0.le
  nlinarith [mul_nonneg e0 ε20, mul_nonneg e0 ε0.le]

namespace Rd
variable (R : Rd ι α)

/-- the labels of the round and the labels from the rest of the process -/
def mrg (ω : ι ⊕ (ι × α) → Option α) (x : ι → α) (r : ι) : α := (ω (.inl r)).getD (x r)

lemma mrg_some {ω : ι ⊕ (ι × α) → Option α} {r : ι} {a : α} (h : ω (.inl r) = some a)
    (x : ι → α) : mrg ω x r = a := by unfold mrg; rw [h]; rfl
lemma mrg_none {ω : ι ⊕ (ι × α) → Option α} {r : ι} (h : ω (.inl r) = none)
    (x : ι → α) : mrg ω x r = x r := by unfold mrg; rw [h]; rfl

/-- length of the list of `r` after the round, a lower bound -/
def ll (r : ι) : ℝ := R.c r * (1 - R.x) - R.lam

lemma ll_pos {r : ι} {a : α} (ha : a ∈ R.Λ r) : 0 < R.ll r := by
  refine R.L'_pos.trans_le ?_
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (R.low ha)
    (by linarith [R.x_le, R.ε1])) _

section
variable {R} {ω : ι ⊕ (ι × α) → Option α} {K : ℕ → ℝ} {e : ℝ} {Q : Law (ι → α)}
  (hω : R.ν.w ω ≠ 0) (hQ : Sol R.G (R.next ω) K e Q)
include hω hQ

lemma later {x : ι → α} (hx : Q.w x ≠ 0) {r : ι} {a : α} (ha : a ∈ R.Λ r)
    (h : ω (.inl r) = none) : x r ∈ R.next ω r := by
  refine hQ.mem x hx r (card_pos.1 ?_)
  have h1 := R.card_next h
  have h2 := R.M_low (R.ν_good hω (.inr (.inl r)))
  have h3 := R.ll_pos ha
  unfold ll at h3
  have : (0 : ℝ) < #(R.next ω r) := by linarith
  exact_mod_cast this

lemma mrg_mem {x : ι → α} (hx : Q.w x ≠ 0) {r : ι} (hr : (R.Λ r).Nonempty) :
    mrg ω x r ∈ R.Λ r := by
  obtain ⟨a, ha⟩ := hr
  rcases h : ω (.inl r) with _ | b
  · rw [mrg_none h]; exact R.next_sub ω r (later hω hQ hx ha h)
  · rw [mrg_some h]; exact R.ν_mem hω h

lemma mrg_legal {x : ι → α} (hx : Q.w x ≠ 0) (r r' : ι) :
    ¬ conf R.G R.Λ (r, mrg ω x r) (r', mrg ω x r') := by
  -- a chosen label is not in conflict with a surviving one
  have key : ∀ {r r' : ι} {a : α}, ω (.inl r) = some a → ω (.inl r') = none →
      ¬ conf R.G R.Λ (r', x r') (r, a) := fun {r r' a} h h' hc => by
    have h1 := (R.mem_next.1 (later hω hQ hx hc.1 h')).2.2 (.inl r) (by simp [rv])
    refine h1 ?_
    rw [h]
    exact (R.kl_some _ _ _).2 hc
  rcases h : ω (.inl r) with _ | a <;> rcases h' : ω (.inl r') with _ | b
  · rw [mrg_none h, mrg_none h']
    exact fun hc => hQ.legal x hx r r'
      ⟨later hω hQ hx hc.1 h, later hω hQ hx hc.2.1 h', hc.2.2⟩
  · rw [mrg_none h, mrg_some h']; exact key h' h
  · rw [mrg_some h, mrg_none h']; exact fun hc => key h h' (conf_symm hc)
  · rw [mrg_some h, mrg_some h']
    exact fun hc => R.ν_good hω (.inl ((r, a), (r', b))) ⟨hc, h, h'⟩

/-- the probability of the labels `z` given the round -/
lemma up_round {ρ k : ℝ} (ρ0 : 0 ≤ ρ) (k0 : 0 ≤ k) (hK : ∀ m, K m = ρ * k ^ m) {S : Finset ι}
    {z : ι → α} (hz : ∀ r ∈ S, z r ∈ R.Λ r) {r₀ : ι} (h₀ : r₀ ∈ S) :
    Q.E (fun x => ind (∀ r ∈ S, mrg ω x r = z r)) ≤ ∑ T ∈ S.powerset,
      ind (∀ r ∈ S, ω (.inl r) = if r ∈ T then none else some (z r))
        * if T = S then ind (R.uk ∅ (r₀, z r₀) ω) * (ρ * k ^ #S) else
          if T = ∅ then 1 else ρ * k ^ #T := by
  have c0 : ∀ T : Finset ι, 0 ≤ if T = S then ind (R.uk ∅ (r₀, z r₀) ω) * (ρ * k ^ #S) else
      if T = ∅ then 1 else ρ * k ^ #T := fun T => by
    split_ifs
    · exact mul_nonneg (ind_nonneg _) (mul_nonneg ρ0 (pow_nonneg k0 _))
    · exact zero_le_one
    · exact mul_nonneg ρ0 (pow_nonneg k0 _)
  set T := S.filter fun r => ω (.inl r) = none with hT
  by_cases h : ∀ r ∈ S, ω (.inl r) = if r ∈ T then none else some (z r)
  · refine le_trans ?_ (single_le_sum (f := fun T => ind (∀ r ∈ S, ω (.inl r)
      = if r ∈ T then none else some (z r)) * if T = S then ind (R.uk ∅ (r₀, z r₀) ω)
        * (ρ * k ^ #S) else if T = ∅ then 1 else ρ * k ^ #T)
      (fun T _ => mul_nonneg (ind_nonneg _) (c0 T)) (mem_powerset.2 (filter_subset _ _ : T ⊆ S)))
    rw [ind_true h, one_mul]
    by_cases h1 : T = ∅
    · have : T ≠ S := fun h2 => by rw [h1] at h2; rw [← h2] at h₀; exact notMem_empty _ h₀
      rw [ite_eq_right this, ite_eq_left h1]
      exact Q.E_ind_le_one _
    · by_cases h2 : ∀ r ∈ T, z r ∈ R.next ω r
      · have h3 : Q.E (fun x => ind (∀ r ∈ S, mrg ω x r = z r)) ≤ ρ * k ^ #T := by
          refine (Q.E_mono fun x => ind_mono fun h3 r hr => ?_).trans
            ((hQ.up T z (ne_empty_iff_nonempty.1 h1) h2).trans_eq (hK _))
          have h4 := h3 r (mem_filter.1 hr).1
          rwa [mrg_none (mem_filter.1 hr).2] at h4
        by_cases h4 : T = S
        · have h5 := (R.mem_next.1 (h2 r₀ (by rw [h4]; exact h₀))).2.2
          rw [ite_eq_left h4, ind_true h5, one_mul]
          rwa [h4] at h3
        · rw [ite_eq_right h4, ite_eq_right h1]; exact h3
      · push Not at h2
        obtain ⟨r, hr, h3⟩ := h2
        refine le_trans (Q.E_le_of (c := 0) fun x hx => (ind_false fun h4 => h3 ?_).le) (c0 T)
        have h5 := h4 r (mem_filter.1 hr).1
        rw [mrg_none (mem_filter.1 hr).2] at h5
        rw [← h5]
        exact later hω hQ hx (hz r (mem_filter.1 hr).1) (mem_filter.1 hr).2
  · refine le_trans (Q.E_le_of (c := 0) fun x hx => (ind_false fun h4 => h ?_).le)
      (sum_nonneg fun T _ => mul_nonneg (ind_nonneg _) (c0 T))
    intro r hr
    split_ifs with h5
    · exact (mem_filter.1 h5).2
    · rcases h6 : ω (.inl r) with _ | b
      · exact absurd (mem_filter.2 ⟨hr, h6⟩) h5
      · rw [← h4 r hr, mrg_some h6]

/-- the probability of one label given the round -/
lemma low_round (e1 : e ≤ 1) {r : ι} {a : α} (ha : a ∈ R.Λ r) :
    ind (ω (.inl r) = some a) + (1 - e) * (ind (ω (.inl r) = none ∧ R.uk ∅ (r, a) ω) / R.ll r
      - (R.M r ω - R.ll r) / R.ll r ^ 2) ≤ Q.E (fun x => ind (mrg ω x r = a)) := by
  have l0 := R.ll_pos ha
  have hM : R.ll r ≤ R.M r ω := R.M_low (R.ν_good hω (.inr (.inl r)))
  have h0 : 0 ≤ (R.M r ω - R.ll r) / R.ll r ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rcases h : ω (.inl r) with _ | b
  · rw [ind_false (show ¬ ((none : Option α) = some a) by simp), zero_add]
    have e2 : (fun x : ι → α => ind (mrg ω x r = a)) = fun x => ind (x r = a) := by
      funext x; rw [mrg_none h]
    rw [e2]
    by_cases h1 : R.uk ∅ (r, a) ω
    · refine le_trans ?_ (hQ.low r a (R.mem_next.2 ⟨h, ha, h1⟩))
      rw [R.card_next h, ind_true (show (none : Option α) = none ∧ R.uk ∅ (r, a) ω from ⟨rfl, h1⟩),
        div_eq_mul_one_div (1 - e)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have M0 : 0 < R.M r ω := by linarith
      have h2 : 1 / R.M r ω - (1 / R.ll r - (R.M r ω - R.ll r) / R.ll r ^ 2)
          = (R.M r ω - R.ll r) ^ 2 / (R.M r ω * R.ll r ^ 2) := by field_simp; ring
      have h3 : 0 ≤ (R.M r ω - R.ll r) ^ 2 / (R.M r ω * R.ll r ^ 2) := by positivity
      linarith
    · rw [ind_false (fun h2 => h1 h2.2), zero_div, zero_sub]
      refine le_trans ?_ (Q.E_nonneg fun _ => ind_nonneg _)
      nlinarith
  · have e2 : (fun x : ι → α => ind (mrg ω x r = a)) = fun _ => ind (some b = some a) := by
      funext x; rw [mrg_some h]; exact ind_congr Option.some_inj.symm
    rw [e2, Law.E_const, ind_false (show ¬ (some b = none ∧ R.uk ∅ (r, a) ω) by simp), zero_div,
      zero_sub]
    nlinarith

end

/-- the bound for `m` labels before the round, from the bound `ρ k ^ m` after it -/
def up' (ρ k : ℝ) (m : ℕ) : ℝ :=
  R.q ^ m * ((1 - R.x + (m + 8) * R.ε ^ 2) * (ρ * ((1 - R.ε) * k) ^ m)
    + ρ * (((1 - R.ε) * k + R.ε / R.L) ^ m - ((1 - R.ε) * k) ^ m - (R.ε / R.L) ^ m)
    + (R.ε / R.L) ^ m)

/-- **One round.** -/
theorem step [Nonempty α] {ρ k e : ℝ} (ρ0 : 0 ≤ ρ) (k0 : 0 ≤ k) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (after : ∀ Λ', Inv R.G R.L' (3 * R.D) R.D'' R.s Λ' →
      ∃ P, Sol R.G Λ' (fun m => ρ * k ^ m) e P) :
    ∃ P, Sol R.G R.Λ (R.up' ρ k) (e + 1000 * R.ε ^ 2) P := by
  obtain ⟨Q, hQ⟩ := R.ν.exists_kernel fun ω hω => after (R.next ω) (R.next_inv (R.ν_good hω))
  refine ⟨R.ν.bind fun ω => (Q ω).map (mrg ω), fun x hx r hr => ?_, fun x hx r r' => ?_,
    fun S z hS hz => ?_, fun r a ha => ?_⟩
  · obtain ⟨ω, hω, h⟩ := R.ν.bind_supp hx
    obtain ⟨x', hx', rfl⟩ := (Q ω).map_supp h
    exact mrg_mem hω (hQ ω hω) hx' hr
  · obtain ⟨ω, hω, h⟩ := R.ν.bind_supp hx
    obtain ⟨x', hx', rfl⟩ := (Q ω).map_supp h
    exact mrg_legal hω (hQ ω hω) hx' r r'
  · obtain ⟨r₀, h₀⟩ := hS
    rw [Law.bind_E]
    simp only [Law.map_E]
    refine (R.ν.E_mono_supp fun ω hω => up_round hω (hQ ω hω) ρ0 k0 (fun _ => rfl) hz h₀).trans ?_
    rw [Law.E_sum]
    have ε1 : 0 ≤ 1 - R.ε := by linarith [R.ε1]
    have q0 : 0 ≤ R.q ^ #S := pow_nonneg (zero_le_one.trans R.q1) _
    have b0 : 0 ≤ R.ε / R.L := div_nonneg R.ε0.le R.L0.le
    set a := (1 - R.ε) * k with ha
    set b := R.ε / R.L with hb
    let f : Finset ι → ℝ := fun T => R.q ^ #S * ρ * (a ^ #T * b ^ (#S - #T))
    have h1 : ∀ T ∈ S.powerset, R.ν.E (fun ω =>
        ind (∀ r ∈ S, ω (.inl r) = if r ∈ T then none else some (z r))
        * if T = S then ind (R.uk ∅ (r₀, z r₀) ω) * (ρ * k ^ #S) else
          if T = ∅ then 1 else ρ * k ^ #T)
        ≤ f T + (if T = S then R.q ^ #S * ((1 - R.x + (#S + 8) * R.ε ^ 2) * (ρ * a ^ #S))
            - R.q ^ #S * ρ * a ^ #S else 0)
          + if T = ∅ then R.q ^ #S * b ^ #S - R.q ^ #S * ρ * b ^ #S else 0 := by
      intro T hT
      have hT' := mem_powerset.1 hT
      by_cases h2 : T = S
      · have h3 : T ≠ ∅ := fun h => by rw [h2] at h; rw [h] at h₀; exact notMem_empty _ h₀
        simp only [ite_eq_left h2, ite_eq_right h3]
        have h4 := mul_le_mul_of_nonneg_right (R.allNone hz h₀) (mul_nonneg ρ0 (pow_nonneg k0 #S))
        rw [← Law.E_mul_const] at h4
        refine le_trans (le_of_eq ?_) (h4.trans_eq ?_)
        · congr 1; funext ω
          rw [mul_assoc]; congr 1
          refine ind_congr (forall₂_congr fun r hr => ?_)
          rw [h2, ite_eq_left hr]
        · simp only [f]
          rw [h2, Nat.sub_self, pow_zero, ha, mul_pow]; ring
      · simp only [ite_eq_right h2]
        rw [Law.E_mul_const]
        have h4 := R.mixed hT' hz
        by_cases h3 : T = ∅
        · simp only [ite_eq_left h3]
          rw [mul_one]
          refine h4.trans_eq ?_
          simp only [f]
          rw [h3, card_empty, pow_zero, pow_zero, Nat.sub_zero]; ring
        · simp only [ite_eq_right h3]
          have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg ρ0 (pow_nonneg k0 #T))
          refine h5.trans_eq ?_
          simp only [f]
          rw [ha, mul_pow]; ring
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_powerset_self S), ite_eq_left (empty_mem_powerset S), ← mul_sum,
      sum_pow_mul_eq_add_pow]
    unfold up'
    rw [← ha, ← hb]; ring
  · rw [Law.bind_E]
    simp only [Law.map_E]
    refine le_trans ?_ (R.ν.E_mono_supp fun ω hω => low_round hω (hQ ω hω) e1 ha)
    rw [Law.E_add, Law.E_smul, Law.E_sub]
    simp only [div_eq_mul_inv]
    rw [Law.E_mul_const, Law.E_mul_const, Law.E_sub, Law.E_const]
    simp only [← div_eq_mul_inv]
    have c0 := R.c0 ha
    have l0 := R.ll_pos ha
    have h1 := R.pick_lower univ ha
    have h2 := div_le_div_of_nonneg_right (R.stay ha) l0.le
    have h3 := div_le_div_of_nonneg_right (sub_le_sub_right (R.M_mean r) (R.ll r))
      (sq_nonneg (R.ll r))
    have h4 := low_num R.ε0 R.ε1 R.x0 R.x_le c0 R.lam0 (R.lam_le.trans
      (mul_le_mul_of_nonneg_left (R.low ha) (by have := sq_nonneg R.ε; linarith))) R.q_le e0 e1
    refine h4.trans (add_le_add h1 (mul_le_mul_of_nonneg_left (sub_le_sub h2 h3) (by linarith)))

end Rd
end
end Pointwise
