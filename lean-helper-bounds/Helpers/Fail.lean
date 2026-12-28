import Helpers.Rank
import Helpers.Heavy
import Helpers.Deadline
import MoreTransversals.LevelStage

/-!
# The probability of a failure at one deadline

The levels of the labels are random and independent. Level at most `j` means early at deadline `j`.
-/

namespace Helpers

open Finset Function Transversals Real
open Palette (upTo mem_upTo law law_nonneg Law event_le late_nonneg)
open ConstantTen (Closed)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {J : ℕ}

/-- The labels that are late at deadline `j`. -/
def lateSet (lv : ι × κ → Fin (J + 1)) (j : ℕ) : Finset (ι × κ) := {v | j < (lv v).val}

@[simp] theorem mem_lateSet {lv : ι × κ → Fin (J + 1)} {j : ℕ} {v : ι × κ} :
    v ∈ lateSet lv j ↔ j < (lv v).val := by simp [lateSet]

/-- The labels in the rows of `I` that avoid the neighbours of `A`. -/
def around (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (I : Finset ι) (A : Finset (ι × κ)) :
    Finset (ι × κ) := {v | v.1 ∈ I ∧ ∀ a ∈ A, ¬ G.Adj a v}

theorem early_eq (lv : ι × κ → Fin (J + 1)) (j : ℕ) (I : Finset ι) (A : Finset (ι × κ)) :
    early G (lateSet lv j) I A = around G I A ∩ upTo lv j := by
  ext v
  simp only [early, around, mem_filter, mem_univ, true_and, mem_lateSet, mem_inter, mem_upTo,
    not_lt]
  tauto

theorem around_card (h : Closed G d F) (I : Finset ι) (A : Finset (ι × κ)) :
    2 * d * #I ≤ #(around G I A) + d * #A := by
  have h1 : (I ×ˢ (univ : Finset κ)) \ around G I A ⊆ A.biUnion fun a ↦ {v | G.Adj a v} := by
    intro v hv
    simp only [around, mem_sdiff, mem_product, mem_univ, and_true, mem_filter, true_and,
      not_and, not_forall, not_not, exists_prop] at hv
    simpa using hv.2 hv.1
  have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ d fun a _ ↦ h.degree a)
  have h3 := le_card_sdiff (around G I A) (I ×ˢ (univ : Finset κ))
  rw [card_product, card_univ, h.size] at h3
  have e : #I * (2 * d) = 2 * d * #I := by ring
  have e' : #A * d = d * #A := by ring
  omega

/-- The levels of the labels of `A` after `j` have a bounded sum. -/
theorem levels_sum {δ τ : ℕ → ℝ} {n : ℝ} (hn : 0 ≤ n) (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j)
    (h0 : ∀ j, 0 ≤ τ j) {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J) {j : ℕ}
    {A : Finset (ι × κ)}
    (hA : ∀ i, j < i → i < J → (#(A ∩ lateSet lv i) : ℝ) ≤ δ i * n) :
    ((∑ v ∈ A, ((lv v).val - (j + 1)) : ℕ) : ℝ) ≤ τ j * n := by
  have e : ∑ v ∈ A, ((lv v).val - (j + 1)) =
      ∑ v, if v ∈ A then (lv v).val - (j + 1) else 0 := by rw [sum_ite_mem, univ_inter]
  rw [e, Palette.sum_levels _ (J - (j + 1)) fun v ↦ by
    have := hJ v
    split_ifs <;> omega]
  push_cast
  calc
    _ ≤ ∑ m ∈ range (J - (j + 1)), δ (j + 1 + m) * n := by
      refine sum_le_sum fun m hm ↦ ?_
      refine le_trans (Nat.cast_le.2 (card_le_card fun v hv ↦ ?_))
        (hA (j + 1 + m) (by omega) (by have := mem_range.1 hm; omega))
      have h2 := (mem_filter.1 hv).2
      by_cases h3 : v ∈ A
      · rw [if_pos h3] at h2
        exact mem_inter.2 ⟨h3, mem_lateSet.2 (by omega)⟩
      · simp [h3] at h2
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Palette.shares hτ h0 _ _) hn

/-- The comparison with a fifth of the time. -/
theorem fifth {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (1 - y ^ 5) ^ 2 ≤ 25 / 4 * (1 - y) * (1 - y ^ 4) := by
  have a1 : 1 - y ^ 5 ≤ 5 * (1 - y) := by
    have : 0 ≤ (1 - y) ^ 2 * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) := by positivity
    nlinarith
  have a2 : 1 - y ^ 5 ≤ 5 / 4 * (1 - y ^ 4) := by
    have : 0 ≤ (1 - y) ^ 2 * (4 * y ^ 3 + 3 * y ^ 2 + 2 * y + 1) := by positivity
    nlinarith
  have a3 : 0 ≤ 1 - y ^ 5 := by linarith [pow_le_one₀ (n := 5) h0 h1]
  calc
    _ = (1 - y ^ 5) * (1 - y ^ 5) := sq _
    _ ≤ (5 * (1 - y)) * (5 / 4 * (1 - y ^ 4)) := by gcongr
    _ = _ := by ring

/-- One set of rows and one set of late labels. -/
theorem pair_le (h : Closed G d F) {K : ℝ} (hK : 0 < K) {I : Finset ι} {A : Finset (ι × κ)}
    (hA : #A ≤ #I) :
    pr (1 - exp (-(K / d))) (fun P ↦ Obs G (around G I A ∩ P) (#I - #A)) ≤
      (25 / 4) ^ (#I - #A) * exp (-(4 / 5 * K)) ^ #A := by
  have hd := h.d_pos
  set y := exp (-(K / (5 * d))) with hy
  have y0 : 0 < y := exp_pos _
  have y1 : y < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (neg_neg_of_pos (by positivity))
  have e5 : exp (-(K / d)) = y ^ 5 := by
    rw [hy, ← exp_nat_mul]; congr 1; push_cast; field_simp
  have e4 : (y ^ 4) ^ d = exp (-(4 / 5 * K)) := by
    rw [hy, ← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; field_simp
  have q1 : y ^ 5 ≤ 1 := pow_le_one₀ y0.le y1.le
  have q2 : y ^ 4 < 1 := pow_lt_one₀ y0.le y1 (by norm_num)
  have key := rank_bound (p := 1 - y ^ 5) (ρ := y ^ 4) (p' := 1 - y) (D := 25 / 4)
    h.degree (by linarith) (by linarith [pow_pos y0 5]) (by positivity) q2 (by norm_num)
    (by linarith) (le_of_eq (by ring)) (fifth y0.le y1.le) (#I - #A) (around G I A)
  rw [e5]
  have hc := around_card h I A
  have hs : 2 * d * (#I - #A) + d * #A ≤ #(around G I A) := by
    rw [Nat.mul_sub]
    have : 2 * d * #A ≤ 2 * d * #I := Nat.mul_le_mul_left _ hA
    have e : 2 * d * #A = d * #A + d * #A := by ring
    omega
  have h1 : (y ^ 4) ^ #(around G I A) ≤ (y ^ 4) ^ (2 * d * (#I - #A)) * exp (-(4 / 5 * K)) ^ #A := by
    rw [← e4, ← pow_mul (y ^ 4) d, ← pow_add]
    exact pow_le_pow_of_le_one (by positivity) q2.le hs
  have h2 : 0 < (y ^ 4) ^ (2 * d * (#I - #A)) := by positivity
  refine le_of_mul_le_mul_left (key.trans ?_) h2
  calc
    _ ≤ (25 / 4 : ℝ) ^ (#I - #A) *
        ((y ^ 4) ^ (2 * d * (#I - #A)) * exp (-(4 / 5 * K)) ^ #A) := by gcongr
    _ = _ := by ring

/-- The exponent per row of the failure probability. -/
noncomputable def rateOf (x τ K ν w : ℝ) : ℝ :=
  log (29 / 4) + x + τ * log w + x * (log (2 * ν / (25 / 4 * x)) - 4 / 5 * K)

open scoped Classical in
/-- The sets of early labels with an obstruction. -/
noncomputable def bads (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj]
    (q : Finset ι × Finset (ι × κ)) : Finset (Finset (ι × κ)) :=
  {P | Obs G (around G q.1 q.2 ∩ P) (#q.1 - #q.2)}

theorem mem_bads {q : Finset ι × Finset (ι × κ)} {P : Finset (ι × κ)} :
    P ∈ bads G q ↔ Obs G (around G q.1 q.2 ∩ P) (#q.1 - #q.2) := by simp [bads]

theorem bads_le (h : Closed G d F) {K : ℝ} (hK : 0 < K) {q : Finset ι × Finset (ι × κ)}
    (hq : #q.2 ≤ #q.1) : ∑ P ∈ bads G q, bern (1 - exp (-(K / d))) P ≤
      (25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * K)) ^ #q.2 := by
  classical
  refine (le_of_eq ?_).trans (pair_le h hK hq)
  rw [pr, bads, sum_filter]
  exact sum_congr rfl fun P _ ↦ by split_ifs <;> simp

/-- The sum over all pairs with more than `x n` late labels. -/
theorem pairs_le (h : Closed G d F) {K x ν : ℝ} (hx : 0 < x) (hν : 0 < ν)
    (hθ : log (2 * ν / (25 / 4 * x)) ≤ 4 / 5 * K) (S : Finset (Finset ι × Finset (ι × κ)))
    (hS : ∀ q ∈ S, x * Fintype.card ι < #q.2 ∧ #q.2 ≤ #q.1) :
    ∑ q ∈ S, (ν / d) ^ #q.2 * ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * K)) ^ #q.2) ≤
      exp (Fintype.card ι *
        (log (29 / 4) + x + x * (log (2 * ν / (25 / 4 * x)) - 4 / 5 * K))) := by
  have hd := h.d_pos
  set n := Fintype.card ι
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = 2 * ν / (25 / 4 * x) * exp (-(4 / 5 * K)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθe]; positivity
  have θl : log θ = log (2 * ν / (25 / 4 * x)) - 4 / 5 * K := by
    rw [hθe, log_mul (by positivity) (exp_pos _).ne', log_exp]; ring
  have θ1 : θ ≤ 1 := by
    rw [← log_nonpos_iff θ0.le, θl]
    linarith
  have e2 : (ν / d) * exp (-(4 / 5 * K)) = θ * (25 / 4 * (x / (2 * d))) := by
    rw [hθe]; field_simp
  have three (q : Finset ι × Finset (ι × κ)) (hq : q ∈ S) :
      (ν / d) ^ #q.2 * ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * K)) ^ #q.2) ≤
        θ ^ (x * n) * ((25 / 4) ^ #q.1 * (x / (2 * d)) ^ #q.2) := by
    obtain ⟨h1, h2⟩ := hS q hq
    have e1 : (25 / 4 : ℝ) ^ #q.1 = (25 / 4) ^ (#q.1 - #q.2) * (25 / 4) ^ #q.2 := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    have h3 : θ ^ #q.2 ≤ θ ^ (x * n) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge θ0 θ1 h1.le
    calc
      _ = (25 / 4) ^ (#q.1 - #q.2) * ((ν / d) * exp (-(4 / 5 * K))) ^ #q.2 := by
        rw [mul_pow]; ring
      _ = θ ^ #q.2 * ((25 / 4) ^ #q.1 * (x / (2 * d)) ^ #q.2) := by
        rw [e2, e1, mul_pow θ, mul_pow (25 / 4 : ℝ)]
        generalize (x / (2 * d) : ℝ) ^ #q.2 = a1
        generalize (25 / 4 : ℝ) ^ #q.2 = a2
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ q ∈ S, θ ^ (x * n) * ((25 / 4) ^ #q.1 * (x / (2 * d)) ^ #q.2) := sum_le_sum three
    _ ≤ ∑ q : Finset ι × Finset (ι × κ),
        θ ^ (x * n) * ((25 / 4) ^ #q.1 * (x / (2 * d)) ^ #q.2) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ S) fun q _ _ ↦ ?_
      have a1 : 0 ≤ θ ^ (x * n) := (rpow_pos_of_pos θ0 _).le
      have a2 : (0 : ℝ) ≤ x / (2 * d) := by positivity
      exact mul_nonneg a1 (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg a2 _))
    _ = θ ^ (x * n) * ((29 / 4) ^ n * (1 + x / (2 * d)) ^ (n * (2 * d))) := by
      have s1 := sum_pow_mul_eq_add_pow (25 / 4 : ℝ) 1 (univ : Finset ι)
      have s2 := sum_pow_mul_eq_add_pow (x / (2 * d)) 1 (univ : Finset (ι × κ))
      simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_prod, h.size] at s1 s2
      rw [add_comm 1 (x / (2 * d)), ← s2, show (29 / 4 : ℝ) = 25 / 4 + 1 by norm_num, ← s1,
        Fintype.sum_prod_type, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun I _ ↦ by rw [mul_sum]
    _ ≤ θ ^ (x * n) * ((29 / 4) ^ n * exp (n * x)) := by
      gcongr
      calc
        _ ≤ exp (x / (2 * d)) ^ (n * (2 * d)) := by
          gcongr
          linarith [add_one_le_exp (x / (2 * d))]
        _ = _ := by
          rw [← exp_nat_mul]
          congr 1
          push_cast
          field_simp
    _ = _ := by
      have e2 : θ ^ (x * n) = exp (n * (x * log θ)) := by
        rw [rpow_def_of_pos θ0]
        congr 1; ring
      have e3 : (29 / 4 : ℝ) ^ n = exp (n * log (29 / 4)) := by
        rw [exp_nat_mul, exp_log (by norm_num)]
      rw [e2, e3, ← exp_add, ← exp_add, θl]
      congr 1
      ring

/-- The sets of early labels of typical size. -/
noncomputable def many (ι κ : Type) [Fintype ι] [Fintype κ] (b : ℝ) : Finset (Finset (ι × κ)) :=
  {P | b ≤ #P}

/-- The obstructions on typical sets, with the clocks accelerated by `1 + ε`. -/
theorem tilt_le (h : Closed G d F) {K ε α : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {T : Finset (Finset (ι × κ))} (hT : T = many ι κ
      (Fintype.card (ι × κ) * (1 - exp (-(K / d))) - α * Fintype.card ι))
    {q : Finset ι × Finset (ι × κ)} (hq : #q.2 ≤ #q.1) :
    ∑ P ∈ bads G q ∩ T,
      bern (1 - exp (-(K / d))) P ≤
      exp (Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K))) *
        ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * ((1 + ε) * K))) ^ #q.2) := by
  have hd := h.d_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.pos
  have hK' : 0 < (1 + ε) * K := by positivity
  have p0 : 0 ≤ 1 - exp (-((1 + ε) * K / d)) := by
    have : exp (-((1 + ε) * K / d)) ≤ 1 := by
      rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity))
    linarith
  have b0 (P : Finset (ι × κ)) : 0 ≤ bern (1 - exp (-((1 + ε) * K / d))) P :=
    bern_nonneg p0 (by linarith [exp_pos (-((1 + ε) * K / d))]) P
  have c0 := exp_pos (Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K)))
  have hc : (Fintype.card (ι × κ) : ℝ) = Fintype.card ι * (2 * d) := by
    rw [Fintype.card_prod, h.size]; push_cast; ring
  have cost : (Fintype.card (ι × κ) : ℝ) * (K / d * ε ^ 2 / 2) +
      α * Fintype.card ι * (ε + ε * (K / d)) ≤
      Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K)) := by
    have e : (Fintype.card (ι × κ) : ℝ) * (K / d * ε ^ 2 / 2) = Fintype.card ι * (K * ε ^ 2) := by
      rw [hc]; field_simp
    have h1 : K / d ≤ K := div_le_self hK.le hd1
    have h2 : α * Fintype.card ι * (ε + ε * (K / d)) ≤ α * Fintype.card ι * (ε + ε * K) := by
      gcongr
    rw [e]
    linarith
  have tilt (P : Finset (ι × κ)) (hP : P ∈ bads G q ∩ T) : bern (1 - exp (-(K / d))) P ≤
      exp (Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K))) *
        bern (1 - exp (-((1 + ε) * K / d))) P := by
    have h0 := (mem_inter.1 hP).2
    rw [hT, many, mem_filter] at h0
    have k0 : 0 < K / d := by positivity
    have a0 : 0 ≤ α * Fintype.card ι := by positivity
    have h1 := bern_tilt k0 hε a0 h0.2
    rw [← mul_div_assoc (1 + ε) K (d : ℝ)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 cost) (b0 P))
  have last := bads_le h hK' hq
  generalize exp (Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K))) = c at tilt c0 ⊢
  generalize 1 - exp (-((1 + ε) * K / d)) = p' at tilt b0 last
  generalize 1 - exp (-(K / d)) = p at tilt ⊢
  generalize bads G q = B at tilt last ⊢
  refine (sum_le_sum tilt).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ last) c0.le
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun P _ _ ↦ b0 P

open scoped Classical in
/-- The weight of one pair. -/
noncomputable def weigh (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (w : ℝ) (j : ℕ)
    (T : Finset (Finset (ι × κ))) (q : Finset ι × Finset (ι × κ)) (lv : ι × κ → Fin (J + 1)) : ℝ :=
  (∏ v ∈ q.2, Palette.late J w⁻¹ j (lv v).val) * if upTo lv j ∈ bads G q ∩ T then 1 else 0

theorem weigh_nonneg {u D ν : ℕ → ℝ} {w : ℝ} (L : Law u D ν w⁻¹) (j : ℕ)
    (T : Finset (Finset (ι × κ))) (q : Finset ι × Finset (ι × κ)) (lv : ι × κ → Fin (J + 1)) : 0 ≤ weigh G w j T q lv :=
  mul_nonneg (prod_nonneg fun _ _ ↦ late_nonneg L _ _) (by split_ifs <;> norm_num)

theorem weigh_event {w : ℝ} (hw : 1 < w) {δ τ : ℕ → ℝ} {n : ℝ} (hn : 0 ≤ n)
    (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j) (h0 : ∀ j, 0 ≤ τ j) (hδ0 : ∀ j, 0 ≤ δ j) {j : ℕ}
    {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J) {T : Finset (Finset (ι × κ))}
    (hT : upTo lv j ∈ T) {I : Finset ι} {A : Finset (ι × κ)}
    (hE : Event G (lateSet lv) (fun i ↦ ⌊δ i * n⌋₊) J j I A) :
    1 ≤ w ^ (τ j * n) * weigh G w j T (I, A) lv := by
  have hw0 : 0 < w := by linarith
  have hO := hE.obs
  rw [early_eq] at hO
  have hO' : upTo lv j ∈ bads G (I, A) ∩ T := mem_inter.2 ⟨mem_bads.2 hO, hT⟩
  have eA (v) (hv : v ∈ A) : Palette.late J w⁻¹ j (lv v).val = w⁻¹ ^ ((lv v).val - (j + 1)) := by
    unfold Palette.late
    exact if_pos ⟨mem_lateSet.1 (hE.sub hv), hJ v⟩
  have key : ((∑ v ∈ A, ((lv v).val - (j + 1)) : ℕ) : ℝ) ≤ τ j * n := by
    refine levels_sum hn hτ h0 hJ fun i h1 h2 ↦ ?_
    refine (Nat.cast_le.2 (hE.later i h1 h2)).trans (Nat.floor_le ?_)
    have := hδ0 i
    positivity
  have e : weigh G w j T (I, A) lv = w⁻¹ ^ (∑ v ∈ A, ((lv v).val - (j + 1))) := by
    unfold weigh
    rw [if_pos hO', mul_one, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl eA
  have h2 : 0 < w ^ (∑ v ∈ A, ((lv v).val - (j + 1))) := pow_pos hw0 _
  rw [e, inv_pow, ← div_eq_mul_inv, one_le_div h2, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hw.le key

theorem weigh_mean (h : Closed G d F) {u D ν : ℕ → ℝ} {w : ℝ}
    (L : Law u D (fun j ↦ ν j / d) w⁻¹) {j : ℕ} (hj : j < J) {K ε α : ℝ}
    (hu : u (j + 1) = exp (-(K / d))) (hK : 0 < K) (hν : 0 < ν j) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {T : Finset (Finset (ι × κ))} (hT : T = many ι κ
      (Fintype.card (ι × κ) * (1 - exp (-(K / d))) - α * Fintype.card ι))
    {q : Finset ι × Finset (ι × κ)} (hq : #q.2 ≤ #q.1) :
    ∑ lv : ι × κ → Fin (J + 1), law u lv * weigh G w j T q lv ≤
      exp (Fintype.card ι * (K * ε ^ 2 + α * (ε + ε * K))) * ((ν j / d) ^ #q.2 *
        ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * ((1 + ε) * K))) ^ #q.2)) := by
  classical
  have hd := h.d_pos
  have e := event_le (V := ι × κ) L hj q.2 (bads G q ∩ T)
  rw [hu] at e
  refine le_trans (le_of_eq ?_) (e.trans
    ((mul_le_mul_of_nonneg_left (tilt_le h hK hε hα hT hq) (pow_nonneg (by positivity) _)).trans
      (le_of_eq (by ring))))
  refine sum_congr rfl fun lv _ ↦ ?_
  unfold weigh
  rw [← mul_assoc]

open scoped Classical in
/-- Few early labels are rare. -/
theorem few_le (h : Closed G d F) {u D ν : ℕ → ℝ} {w : ℝ} (L : Law u D ν w⁻¹) {j : ℕ}
    (hj : j < J) {K α : ℝ} (hu : u (j + 1) = exp (-(K / d))) (hK : 0 < K) (hα : 0 ≤ α) :
    ∑ lv : ι × κ → Fin (J + 1), law u lv * (if upTo lv j ∉ many ι κ
        (Fintype.card (ι × κ) * (1 - exp (-(K / d))) - α * Fintype.card ι) then 1 else 0) ≤
      exp (Fintype.card ι * -(α ^ 2 / (4 * d))) := by
  have hd := h.d_pos
  obtain ⟨b, hb⟩ : ∃ b, b = Fintype.card (ι × κ) * (1 - exp (-(K / d))) - α * Fintype.card ι :=
    ⟨_, rfl⟩
  have e := event_le (V := ι × κ) L hj ∅ {P | (#P : ℝ) < b}
  rw [hu] at e
  simp only [prod_empty, mul_one, card_empty, pow_zero, one_mul] at e
  have q1 : exp (-(K / d)) ≤ 1 := by
    rw [← exp_zero]; exact exp_le_exp.2 (neg_nonpos.2 (by positivity))
  have f := bern_few (V := ι × κ) (p := 1 - exp (-(K / d))) (a := α * Fintype.card ι)
    (θ := α / (2 * d)) (by linarith) (by linarith [exp_pos (-(K / d))]) (by positivity)
  rw [← hb] at f ⊢
  refine le_trans (le_of_eq ?_) ((e.trans f).trans (le_of_eq ?_))
  · refine sum_congr rfl fun lv _ ↦ ?_
    simp [many]
  · congr 1
    rw [Fintype.card_prod, h.size]
    push_cast
    field_simp
    ring

open scoped Classical in
/-- **The failure at one deadline.** The clocks are accelerated by `1 + ε`, and `α` bounds the
deviation of the number of early labels for a row. -/
theorem fail_le (h : Closed G d F) {u D ν : ℕ → ℝ} {w : ℝ} (hw : 1 < w)
    (L : Law u D (fun j ↦ ν j / d) w⁻¹) {j : ℕ} (hj : j < J) {δ τ : ℕ → ℝ} {K ε α : ℝ}
    (hu : u (j + 1) = exp (-(K / d))) (hK : 0 < K) (hδ : 0 < δ j) (hν : 0 < ν j)
    (hε : 0 ≤ ε) (hα : 0 ≤ α)
    (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j) (h0 : ∀ j, 0 ≤ τ j) (hδ0 : ∀ j, 0 ≤ δ j)
    (hθ : log (2 * ν j / (25 / 4 * δ j)) ≤ 4 / 5 * ((1 + ε) * K)) :
    ∑ lv : ι × κ → Fin (J + 1), law u lv * (if (∀ v, (lv v).val < J) ∧ ∃ I A,
        Event G (lateSet lv) (fun i ↦ ⌊δ i * Fintype.card ι⌋₊) J j I A then 1 else 0) ≤
      exp (Fintype.card ι * -(α ^ 2 / (4 * d))) +
      exp (Fintype.card ι * (rateOf (δ j) (τ j) ((1 + ε) * K) (ν j) w +
        (K * ε ^ 2 + α * (ε + ε * K)))) := by
  have hw0 : 0 < w := by linarith
  have few := few_le (J := J) h L hj hu hK hα
  obtain ⟨T, hT⟩ : ∃ T, T = many ι κ
    (Fintype.card (ι × κ) * (1 - exp (-(K / d))) - α * Fintype.card ι) := ⟨_, rfl⟩
  rw [← hT] at few
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = w ^ (τ j * n) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact rpow_pos_of_pos hw0 _
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset ι × Finset (ι × κ)),
      ∀ q, q ∈ S ↔ δ j * n < #q.2 ∧ #q.2 ≤ #q.1 := ⟨univ.filter
        fun q : Finset ι × Finset (ι × κ) ↦ δ j * n < #q.2 ∧ #q.2 ≤ #q.1, by simp⟩
  rw [← hn] at few ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = exp (n * (K * ε ^ 2 + α * (ε + ε * K))) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ exp_pos _
  have mean {q : Finset ι × Finset (ι × κ)} (hq : #q.2 ≤ #q.1) :
      ∑ lv : ι × κ → Fin (J + 1), law u lv * weigh G w j T q lv ≤ c * ((ν j / d) ^ #q.2 *
        ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * ((1 + ε) * K))) ^ #q.2)) := by
    rw [hc, hn]
    exact weigh_mean (J := J) h L hj hu hK hν hε hα hT hq
  have one (lv : ι × κ → Fin (J + 1)) : (if (∀ v, (lv v).val < J) ∧ ∃ I A,
      Event G (lateSet lv) (fun i ↦ ⌊δ i * n⌋₊) J j I A then (1 : ℝ) else 0) ≤
      (if upTo lv j ∉ T then 1 else 0) + ∑ q ∈ S, W * weigh G w j T q lv := by
    have pos (q : Finset ι × Finset (ι × κ)) : 0 ≤ W * weigh G w j T q lv :=
      mul_nonneg hW0.le (weigh_nonneg L j T q lv)
    have pos' : (0 : ℝ) ≤ if upTo lv j ∉ T then 1 else 0 := by split_ifs <;> norm_num
    by_cases hf : (∀ v, (lv v).val < J) ∧ ∃ I A,
      Event G (lateSet lv) (fun i ↦ ⌊δ i * n⌋₊) J j I A
    swap
    · rw [if_neg hf]
      exact add_nonneg pos' (sum_nonneg fun q _ ↦ pos q)
    rw [if_pos hf]
    by_cases ht : upTo lv j ∈ T
    swap
    · rw [if_pos ht]
      linarith [sum_nonneg fun q (_ : q ∈ S) ↦ pos q]
    obtain ⟨hJ, I, A, hE⟩ := hf
    have hm : (I, A) ∈ S := (hS _).2 ⟨Nat.lt_of_floor_lt hE.many, hE.few⟩
    have h1 := weigh_event hw hn0 hτ h0 hδ0 hJ ht hE
    rw [← hW] at h1
    have h2 := single_le_sum (f := fun q ↦ W * weigh G w j T q lv) (fun q _ ↦ pos q) hm
    linarith
  calc
    _ ≤ ∑ lv : ι × κ → Fin (J + 1), law u lv *
        ((if upTo lv j ∉ T then 1 else 0) + ∑ q ∈ S, W * weigh G w j T q lv) :=
      sum_le_sum fun lv _ ↦ mul_le_mul_of_nonneg_left (one lv) (law_nonneg L lv)
    _ = ∑ lv : ι × κ → Fin (J + 1), law u lv * (if upTo lv j ∉ T then 1 else 0) +
        W * ∑ q ∈ S, ∑ lv : ι × κ → Fin (J + 1), law u lv * weigh G w j T q lv := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ ↦ sum_congr rfl fun lv _ ↦ by ring
    _ ≤ exp (n * -(α ^ 2 / (4 * d))) + W * ∑ q ∈ S, c * ((ν j / d) ^ #q.2 *
        ((25 / 4) ^ (#q.1 - #q.2) * exp (-(4 / 5 * ((1 + ε) * K))) ^ #q.2)) :=
      add_le_add few (mul_le_mul_of_nonneg_left
        (sum_le_sum fun q hq ↦ mean ((hS q).1 hq).2) hW0.le)
    _ ≤ exp (n * -(α ^ 2 / (4 * d))) + W * (c * exp (n * (log (29 / 4) + δ j +
        δ j * (log (2 * ν j / (25 / 4 * δ j)) - 4 / 5 * ((1 + ε) * K))))) := by
      rw [← mul_sum]
      have := pairs_le h hδ hν hθ S fun q hq ↦ by rw [← hn]; exact (hS q).1 hq
      rw [← hn] at this
      gcongr
    _ = _ := by
      have e1 : W = exp (n * (τ j * log w)) := by
        rw [hW, rpow_def_of_pos hw0]
        congr 1; ring
      rw [e1, hc, ← exp_add, ← exp_add, rateOf]
      congr 2
      ring

end Helpers
