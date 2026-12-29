import Pointwise.RoundLaw

/-!
# One round and the rest of the process

`Sol G Λ K e P`: the law `P` gives compatible labels to all rows with nonempty lists, `m` given
labels have probability at most `K m`, and each single label at least `(1 - e) / length`.
`Rd.step` makes such a law from one round and laws for all states after it.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- a law for the rows that still have a list -/
structure Sol (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (K : ℕ → ℝ) (e : ℝ)
    (P : Law (ι → α)) : Prop where
  mem : ∀ x, P.w x ≠ 0 → ∀ r, (Λ r).Nonempty → x r ∈ Λ r
  legal : ∀ x, P.w x ≠ 0 → ∀ r r', ¬ conf G Λ (r, x r) (r', x r')
  up : ∀ (S : Finset ι) (z : ι → α), S.Nonempty → (∀ r ∈ S, z r ∈ Λ r) →
    P.E (fun x => ind (∀ r ∈ S, x r = z r)) ≤ K #S
  low : ∀ r, ∀ a ∈ Λ r, (1 - e) / #(Λ r) ≤ P.E (fun x => ind (x r = a))

namespace Rd
variable (R : Rd ι α)

/-- length of the lists after the round -/
def L' : ℝ := R.L * (1 - R.x) - R.lam
/-- degrees after the round -/
def D'' : ℝ := (1 - R.ε) * R.D' + R.lam

/-- the lists after the round -/
def next (ω : ι ⊕ (ι × α) → Option α) (r : ι) : Finset α :=
  if ω (.inl r) = none then (R.Λ r).filter fun a => R.uk ∅ (r, a) ω else ∅

lemma mem_next {ω : ι ⊕ (ι × α) → Option α} {r : ι} {a : α} :
    a ∈ R.next ω r ↔ ω (.inl r) = none ∧ a ∈ R.Λ r ∧ R.uk ∅ (r, a) ω := by
  unfold next
  split_ifs with h
  · simp [h]
  · simp [h]

lemma next_sub (ω : ι ⊕ (ι × α) → Option α) (r : ι) : R.next ω r ⊆ R.Λ r :=
  fun _ h => (R.mem_next.1 h).2.1

lemma lam0 : 0 ≤ R.lam := by unfold lam; have := R.D0'; positivity
lemma lam_le : R.lam ≤ 800 * R.ε ^ 2 * R.L := by
  unfold lam; nlinarith [R.LD, sq_nonneg R.ε]
lemma L'_pos : 0 < R.L' := by
  have h := R.L0
  have h1 := R.lam_le
  have h2 := R.x_le
  have h3 := R.ε3
  have h4 := R.ε1
  unfold L'
  nlinarith [mul_le_mul_of_nonneg_left h2 h.le, mul_le_mul_of_nonneg_left h3 h.le]

/-- number of labels that are not killed -/
def M (r : ι) (ω : ι ⊕ (ι × α) → Option α) : ℝ := ∑ a, ind (a ∈ R.Λ r) * ind (R.uk ∅ (r, a) ω)

variable {ω : ι ⊕ (ι × α) → Option α}

lemma card_next {r : ι} (h : ω (.inl r) = none) : (#(R.next ω r) : ℝ) = R.M r ω := by
  have : (#(R.next ω r) : ℝ) = ∑ a, ind (a ∈ R.next ω r) := by
    rw [sum_ind]; congr 2; ext; simp
  rw [this]
  refine sum_congr rfl fun a _ => ?_
  rw [← ind_and]
  exact ind_congr (R.mem_next.trans ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩)

/-- Without the event for the list of `r`, few labels are killed. -/
lemma M_low {r : ι} (h : ¬ R.B (.inr (.inl r)) ω) : R.c r * (1 - R.x) - R.lam ≤ R.M r ω := by
  have h1 : ∑ v, R.Zi r v (ω v) < R.c r * R.x + R.lam := not_le.1 h
  have h2 : R.c r - R.M r ω ≤ ∑ v, R.Zi r v (ω v) := by
    unfold M Zi
    rw [← R.sum_mem, ← sum_sub_distrib, sum_comm]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : R.uk ∅ (r, a) ω
    · rw [ind_true ha, mul_one, sub_self]; exact sum_nonneg fun _ _ => ind_nonneg _
    · rw [ind_false ha, mul_zero, sub_zero]
      unfold uk at ha
      push Not at ha
      obtain ⟨v, _, hv⟩ := ha
      refine (ind_le_one _).trans ?_
      rw [← ind_true hv]
      exact single_le_sum (f := fun v => ind (R.kl (r, a) v (ω v))) (fun _ _ => ind_nonneg _)
        (mem_univ v)
  linarith

/-- The state after a good round. -/
lemma next_inv (h : ∀ k, ¬ R.B k ω) : Inv R.G R.L' (3 * R.D) R.D'' R.s (R.next ω) where
  low r := by
    by_cases h1 : ω (.inl r) = none
    · rcases (R.Λ r).eq_empty_or_nonempty with h2 | ⟨a, ha⟩
      · exact Or.inl (subset_empty.1 (h2 ▸ R.next_sub ω r))
      · right
        rw [R.card_next h1]
        refine le_trans ?_ (R.M_low (h _))
        have h3 : 0 ≤ 1 - R.x := by linarith [R.x_le, R.ε1]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right (R.low ha) h3) _
    · left; unfold next; rw [ite_eq_right h1]
  up r := (Nat.cast_le.2 (card_le_card (R.next_sub ω r))).trans (R.inv.up r)
  deg u := by
    have h1 : ∑ v, R.Zj u v (ω v) < (1 - R.ε) * R.D' + R.lam := not_le.1 (h (.inr (.inr u)))
    refine le_trans ?_ h1.le
    rw [deg_eq, Fintype.sum_sum_type]
    have h2 : ∑ w, R.Zj u (.inr w) (ω (.inr w)) = 0 := sum_eq_zero fun _ _ => rfl
    rw [h2, add_zero]
    refine sum_le_sum fun r _ => ?_
    change _ ≤ ind (ω (.inl r) = none) * ldeg R.G R.Λ u r
    unfold Pointwise.ldeg
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← ind_and]
    exact ind_mono fun hc => ⟨(R.mem_next.1 hc.2.1).1, conf_mono (R.next_sub ω) hc⟩
  loc u r := (ldeg_mono (R.next_sub ω) u r).trans (R.inv.loc u r)

/-! ### The law of the round -/

/-- independent variables conditional on no bad event -/
def ν : Law (ι ⊕ (ι × α) → Option α) := cond R.p R.B univ

lemma ν_dom : Dom R.p R.q R.ν := R.loc.dom univ

lemma ν_good (h : R.ν.w ω ≠ 0) (k : K ι α) : ¬ R.B k ω :=
  (cond_supp (R.loc.pos univ) h).2 k (mem_univ k)

lemma ν_mem (h : R.ν.w ω ≠ 0) {r : ι} {a : α} (ha : ω (.inl r) = some a) : a ∈ R.Λ r := by
  have h1 := (cond_supp (R.loc.pos univ) h).1 (.inl r)
  rw [ha] at h1
  exact R.p_supp h1

/-- (a): the rows in `T` get no label, the rows in `S \ T` get the labels `z r`. -/
lemma mixed {S T : Finset ι} (hT : T ⊆ S) {z : ι → α} (hz : ∀ r ∈ S, z r ∈ R.Λ r) :
    R.ν.E (fun ω => ind (∀ r ∈ S, ω (.inl r) = if r ∈ T then none else some (z r)))
      ≤ R.q ^ #S * ((1 - R.ε) ^ #T * (R.ε / R.L) ^ (#S - #T)) := by
  have h := rows_dom R.ν_dom S (fun r o => ind (o = if r ∈ T then none else some (z r)))
    fun _ _ => ind_nonneg _
  simp only [ind_all]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans R.q1) _))
  have e1 : 0 ≤ 1 - R.ε := by linarith [R.ε1]
  calc ∏ r ∈ S, (R.p (.inl r)).E (fun o => ind (o = if r ∈ T then none else some (z r)))
      ≤ ∏ r ∈ S, if r ∈ T then 1 - R.ε else R.ε / R.L := by
        refine prod_le_prod₀ (fun r _ => Law.E_nonneg _ fun _ => ind_nonneg _) fun r hr => ?_
        split_ifs with h1
        · exact (R.p_none (hz r hr)).le
        · exact (R.p_some (hz r hr)).trans_le (R.rate_le (hz r hr))
    _ = _ := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_eq_right.2 hT]
        congr 2
        rw [← card_sdiff_of_subset hT]; congr 1; ext; simp

/-- (c): all rows in `S` stay without label, and the label of one of them survives. -/
lemma allNone {S : Finset ι} {z : ι → α} (hz : ∀ r ∈ S, z r ∈ R.Λ r) {r₀ : ι} (h₀ : r₀ ∈ S) :
    R.ν.E (fun ω => ind (∀ r ∈ S, ω (.inl r) = none) * ind (R.uk ∅ (r₀, z r₀) ω))
      ≤ R.q ^ #S * (1 - R.ε) ^ #S * (1 - R.x + (#S + 8) * R.ε ^ 2) := by
  have h1 : R.ν.E (fun ω => ind (∀ r ∈ S, ω (.inl r) = none) * ind (R.uk ∅ (r₀, z r₀) ω))
      ≤ R.ν.E (fun ω => ind (∀ r ∈ S, ω (.inl r) = none) * ind (R.uk S (r₀, z r₀) ω)) :=
    R.ν.E_mono fun ω => mul_le_mul_of_nonneg_left
      (ind_mono fun h v _ => h v (by simp [rv])) (ind_nonneg _)
  refine h1.trans ?_
  have h2 := R.loc.upper univ (A := rv S) (C := (rv S)ᶜ) disjoint_compl_right
    (f := fun ω => ind (∀ r ∈ S, ω (.inl r) = none)) (g := fun ω => ind (R.uk S (r₀, z r₀) ω))
    (fun _ => ind_nonneg _) (fun _ => ind_nonneg _)
    (dep_ind fun ω ω' h => forall₂_congr fun r hr => by rw [h _ (mem_rv.2 hr)])
    (dep_ind fun ω ω' h => forall₂_congr fun v hv => by rw [h v (mem_compl.2 hv)])
  refine h2.trans ?_
  have e : (Law.pi R.p).E (fun ω => ind (∀ r ∈ S, ω (.inl r) = none)) = (1 - R.ε) ^ #S := by
    simp only [ind_all]
    rw [R.rows_E S fun _ o => ind (o = none), ← prod_const]
    exact prod_congr rfl fun r hr => R.p_none (hz r hr)
  rw [e, rv_card]
  refine mul_le_mul_of_nonneg_left (R.survive _ S (hz r₀ h₀)) ?_
  have e1 : 0 ≤ 1 - R.ε := by linarith [R.ε1]
  exact mul_nonneg (pow_nonneg (zero_le_one.trans R.q1) _) (pow_nonneg e1 _)

/-- (d): `r` stays without label and `a` survives. -/
lemma stay {r : ι} {a : α} (ha : a ∈ R.Λ r) :
    1 - R.q * R.ε - R.q * R.x ≤ R.ν.E (fun ω => ind (ω (.inl r) = none ∧ R.uk ∅ (r, a) ω)) := by
  have h1 : ∀ ω : ι ⊕ (ι × α) → Option α, 1 - ind (¬ ω (.inl r) = none)
      - ∑ v, ind (R.kl (r, a) v (ω v)) ≤ ind (ω (.inl r) = none ∧ R.uk ∅ (r, a) ω) := fun ω => by
    have s0 : 0 ≤ ∑ v, ind (R.kl (r, a) v (ω v)) := sum_nonneg fun _ _ => ind_nonneg _
    by_cases h : ω (.inl r) = none
    · by_cases h' : R.uk ∅ (r, a) ω
      · rw [ind_true (show ω (.inl r) = none ∧ R.uk ∅ (r, a) ω from ⟨h, h'⟩)]
        linarith [ind_nonneg (¬ ω (.inl r) = none)]
      · rw [ind_false (not_and_of_not_right _ h'), ind_false (not_not.2 h)]
        unfold uk at h'
        push Not at h'
        obtain ⟨v, _, hv⟩ := h'
        have h2 := single_le_sum (f := fun v => ind (R.kl (r, a) v (ω v)))
          (fun _ _ => ind_nonneg _) (mem_univ v)
        beta_reduce at h2
        rw [ind_true hv] at h2
        linarith
    · rw [ind_false (not_and_of_not_left _ h), ind_true h]; linarith
  refine le_trans ?_ (R.ν.E_mono h1)
  rw [Law.E_sub, Law.E_sub, Law.E_const, Law.E_sum]
  have h2 : R.ν.E (fun ω => ind (¬ ω (.inl r) = none)) ≤ R.q * R.ε := by
    have h3 := R.ν_dom {.inl r} (fun ω => ind (¬ ω (.inl r) = none)) (fun _ => ind_nonneg _)
      (dep_single _ fun o => ind (¬ o = none))
    rw [Law.pi_E_single R.p (.inl r) fun o => ind (¬ o = none), card_singleton, pow_one] at h3
    have h5 : (R.p (.inl r)).E (fun o => ind (¬ o = none)) = R.ε := by
      simp only [ind_not]
      rw [Law.E_sub, Law.E_const, R.p_none ha]; ring
    rwa [h5] at h3
  have h4 : ∑ v, R.ν.E (fun ω => ind (R.kl (r, a) v (ω v))) ≤ R.q * R.x := by
    rw [← R.sum_Kp (u := (r, a)) ha, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h3 := R.ν_dom {v} (fun ω => ind (R.kl (r, a) v (ω v))) (fun _ => ind_nonneg _)
      (dep_single _ fun o => ind (R.kl (r, a) v o))
    rwa [Law.pi_E_single R.p v fun o => ind (R.kl (r, a) v o), card_singleton, pow_one] at h3
  linarith

lemma M_mean (r : ι) : R.ν.E (R.M r) ≤ R.c r * (1 - R.x + 8 * R.ε ^ 2) := by
  unfold M
  rw [Law.E_sum, ← R.sum_mem, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Law.E_smul]
  by_cases ha : a ∈ R.Λ r
  · refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    have h := R.survive univ ∅ (u := (r, a)) ha
    rwa [card_empty, Nat.cast_zero, zero_add] at h
  · rw [ind_false ha, zero_mul, zero_mul]

end Rd
end
end Pointwise
