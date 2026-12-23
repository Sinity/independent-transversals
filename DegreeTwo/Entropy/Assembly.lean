module

public import DegreeTwo.Entropy.Global
public import DegreeTwo.Entropy.Positive
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The entropy argument: the parts, and the conclusion from them

`Layout.Checks L` lists what the argument needs about a layout `L` of a reduced graph with at least
thirteen rows, one field per part. `Layout.Checks.log_count` derives
`log (count G) ≥ n * (log 2 + 0.05334999)`, and `Layout.Checks.large` that `G` is not close to the
bound `2 ^ (n + 1)`. The parts are proved in the other files of this folder.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy

theorem sum_ow {α : Type} [DecidableEq α] (T : Finset α) :
    ∑ E ∈ T.powerset, ow T.card E.card = 1 := by
  rw [sum_powerset_apply_card (fun k => ow T.card k)]
  have : ∀ k ∈ range (T.card + 1), T.card.choose k • ow T.card k = 1 / ((T.card : ℝ) + 1) := by
    intro k hk
    have : (0 : ℝ) < T.card.choose k := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))
    unfold ow
    rw [nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

variable {R : Type} [Fintype R] {G : Graph R}

/-- The average over the sets of earlier rows. -/
def avg (T : Finset R) (f : Finset R → ℝ) : ℝ := ∑ E ∈ T.powerset, ow T.card E.card * f E

omit [Fintype R] in
theorem avg_add (T : Finset R) (f h : Finset R → ℝ) :
    avg T (fun E => f E + h E) = avg T f + avg T h := by
  unfold avg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => mul_add _ _ _

omit [Fintype R] in
theorem avg_const (T : Finset R) (a : ℝ) : avg T (fun _ => a) = a := by
  unfold avg
  rw [← sum_mul, sum_ow, one_mul]

namespace Layout
variable (L : Layout G)

/-- The rows that receive donors. -/
def hubs (_ : Layout G) : Finset R := univ.filter fun A => qtype G A ≠ 0

/-- The roots with a group of their own. -/
def single : Finset (Vertex R) := univ.filter fun v => L.hub v = none

/-- The fees of the two-row deletions charged at the bridge `v`. -/
def bridgeFee (x : Choice R) (v : Vertex R) : ℤ :=
  ∑ A ∈ univ.filter (fun A => qtype G A = 2 ∧ role G A = 1 ∧ L.br A = v), L.cycFee x A

/-- **The parts of the entropy argument.** -/
structure Checks : Prop where
  /-- the groups partition the labels -/
  partition : ∀ f : Vertex R → ℤ, ∑ v, f v = ∑ A ∈ hubs L, ∑ v ∈ L.roots A,
    f v + ∑ v ∈ L.single, f v
  notMem : ∀ A, A ∉ L.T A
  /-- the table `PAST` is positive -/
  c_pos : ∀ A E x, Legal G x → 0 < L.c A E x
  /-- the condition on the weights -/
  weight : ∀ A S x₀ v, A ∉ S → Legal G x₀ →
    ∑ x ∈ (cell G S x₀).filter (fun x => x A = v), L.rho A (S ∩ L.T A) x ≤ ∑ x ∈ cell G S x₀,
      L.g A (S ∩ L.T A) x
  /-- the atoms are lower bounds -/
  atom : ∀ x, Legal G x → ∀ A, (L.atomSum (A, x A) x : ℝ) ≤
    RR * UNIT * avg (L.T A) fun E => Real.log (L.rho A E x / 2) + 1 - L.g A E x - L.tax x A E
  /-- the restored terms; only the sum over the assignments balances, since a transfer has
  its linear terms at both ends of a switch and is restored at one -/
  restore : ∀ A, ((∑ x ∈ legal G, ∑ a, L.moveSum (A, a) x : ℤ) : ℝ) ≤
    RR * UNIT * ∑ x ∈ legal G, avg (L.T A) (L.tax x A)
  /-- the row inequality -/
  row : ∀ x, Legal G x → ∀ A, -(RR * 10000 : ℝ) ≤
    RR * UNIT * avg (L.T A) (fun E => Real.log (L.c A E x) - L.g A E x * (L.c A E x - 1)) +
      RR * (L.rowBias x A : ℝ)
  /-- the charges cancel -/
  cancel : ∀ x, Legal G x → ∑ A, L.rowBias x A ≤ ∑ v, L.rootCh x v + ∑ A ∈ hubs L, L.hubCh x A
  /-- the deletion fees -/
  fee : ∀ A ∈ hubs L, 0 ≤ ∑ x ∈ legal G, L.fee x A
  cycFee : ∀ v, 0 ≤ ∑ x ∈ legal G, L.bridgeFee x v
  /-- the finite inequalities -/
  hub : ∀ A ∈ hubs L, GROUP * RR * ((L.roots A).card * (legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G,
    L.hubScore x A
  one : ∀ v ∈ L.single, GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x v

theorem rho_pos (A : R) (E : Finset R) (x : Choice R) : 0 < L.rho A E x := by
  unfold rho
  split_ifs with h
  · exact h
  · exact one_pos

variable {L}

/-- The scheme of weights. -/
def Checks.scheme (h : L.Checks) : Scheme G where
  T := L.T
  g := L.g
  c := L.c
  ρ := L.rho
  notMem := h.notMem
  c_pos := h.c_pos
  ρ_pos := fun A E x _ => L.rho_pos A E x
  past := by
    intro A E x y hxy
    have h1 : freeOn G E x A = freeOn G E y A :=
      filter_congr fun a _ => forall₂_congr fun j hj => by rw [hxy j hj]
    have h2 : hitsOn G E x A = hitsOn G E y A := by
      unfold hitsOn
      congr 1
      exact filter_congr fun u _ => and_congr_right fun hu => by unfold Sel; rw [hxy _ hu]
    show L.c A E x = L.c A E y
    unfold Layout.c stateOn
    rw [h1, h2]
  weight := h.weight

theorem Checks.cards (h : L.Checks) :
    ∑ A ∈ hubs L, (L.roots A).card + L.single.card = 4 * Fintype.card R := by
  have := h.partition fun _ => 1
  simp only [sum_const, card_univ, mul_one, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin] at this
  push_cast at this
  zify
  linarith

/-- The integer part: groups, cancellation and fees. -/
theorem Checks.total (h : L.Checks) :
    GROUP * RR * (Fintype.card R * (legal G).card : ℕ) + RR * ∑ x ∈ legal G, ∑ A, L.rowBias x A ≤
      ∑ x ∈ legal G, ∑ v, ((if Sel x v then L.atomSum v x else 0) + L.moveSum v x) := by
  have e1 : ∀ x, ∑ v, ((if Sel x v then L.atomSum v x else 0) + L.moveSum v x) =
      (∑ A ∈ hubs L, L.hubScore x A + ∑ v ∈ L.single, L.score x v) +
        RR * ((∑ v, L.rootCh x v + ∑ A ∈ hubs L, L.hubCh x A) + ∑ A ∈ hubs L, L.fee x A + ∑ v,
          L.bridgeFee x v) := by
    intro x
    have a1 : ∑ v, ((if Sel x v then L.atomSum v x else 0) + L.moveSum v x) =
        ∑ v, L.score x v + RR * (∑ v, L.rootCh x v + ∑ v, L.bridgeFee x v) := by
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      unfold score bridgeFee
      ring
    have a2 : ∑ A ∈ hubs L, L.hubScore x A = ∑ A ∈ hubs L, ∑ v ∈ L.roots A, L.score x v -
        RR * (∑ A ∈ hubs L, L.hubCh x A + ∑ A ∈ hubs L, L.fee x A) := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      rfl
    rw [a1, a2, h.partition (L.score x)]
    ring
  have f1 : 0 ≤ ∑ x ∈ legal G, ∑ A ∈ hubs L, L.fee x A := by
    rw [sum_comm]
    exact sum_nonneg fun A hA => h.fee A hA
  have f2 : 0 ≤ ∑ x ∈ legal G, ∑ v, L.bridgeFee x v := by
    rw [sum_comm]
    exact sum_nonneg fun v _ => h.cycFee v
  have c1 : ∑ x ∈ legal G, ∑ A, L.rowBias x A ≤ ∑ x ∈ legal G,
      (∑ v, L.rootCh x v + ∑ A ∈ hubs L, L.hubCh x A) :=
    sum_le_sum fun x hx => h.cancel x (mem_filter.mp hx).2
  have g1 : GROUP * RR * (4 * (Fintype.card R * (legal G).card : ℕ)) ≤
      4 * ∑ x ∈ legal G, (∑ A ∈ hubs L, L.hubScore x A + ∑ v ∈ L.single, L.score x v) := by
    have s1 := sum_le_sum h.hub
    have s2 := sum_le_sum h.one
    rw [← mul_sum, ← mul_sum] at s1
    rw [sum_const, ← mul_sum, nsmul_eq_mul] at s2
    rw [sum_add_distrib, sum_comm, sum_comm (s := legal G) (t := L.single), mul_add]
    refine le_trans (le_of_eq ?_) (add_le_add s1 s2)
    have hc : ((∑ A ∈ hubs L, (L.roots A).card : ℕ) : ℤ) + L.single.card = 4 * Fintype.card R := by
      exact_mod_cast h.cards
    push_cast at hc ⊢
    rw [← sum_mul]
    linear_combination (-(GROUP * RR * ((legal G).card : ℤ))) * hc
  simp only [e1]
  have hRR : (0 : ℤ) < RR := by decide
  have c2 := mul_le_mul_of_nonneg_left c1 hRR.le
  have c3 := mul_nonneg hRR.le f1
  have c4 := mul_nonneg hRR.le f2
  simp only [sum_add_distrib, ← mul_sum, mul_add] at c2 g1 ⊢
  linarith

/-- **Conclusion.** -/
theorem Checks.log_count (h : L.Checks) :
    Fintype.card R * (Real.log 2 + 0.05334999) ≤ Real.log (count G) := by
  have hN : 0 < count G := count_pos G
  have hN' : (0 : ℝ) < count G := by exact_mod_cast hN
  have hcard : ((legal G).card : ℝ) = count G := by rw [card_legal]
  have hRR : (0 : ℝ) < (RR : ℝ) := by unfold RR; norm_num
  have hU : (0 : ℝ) < (UNIT : ℝ) := by unfold UNIT; norm_num
  have hb := h.scheme.bound
  -- one row at one assignment
  have hrow : ∀ x ∈ legal G, ∀ A : R,
      (RR * UNIT * Real.log 2 - RR * 10000 : ℝ) +
        ((L.atomSum (A, x A) x : ℤ) + RR * UNIT * avg (L.T A) (L.tax x A)
          - RR * L.rowBias x A : ℝ) ≤
        RR * UNIT * avg (L.T A) fun E => Real.log (L.rho A E x) + Real.log (L.c A E x) + 1 -
          L.c A E x * L.g A E x := by
    intro x hx A
    have hl := (mem_filter.mp hx).2
    have e : (fun E => Real.log (L.rho A E x) + Real.log (L.c A E x) + 1 - L.c A E x * L.g A E x) =
        fun E => (Real.log 2 +
          ((Real.log (L.rho A E x / 2) + 1 - L.g A E x - L.tax x A E) + L.tax x A E)) +
          (Real.log (L.c A E x) - L.g A E x * (L.c A E x - 1)) := by
      funext E
      rw [Real.log_div (L.rho_pos A E x).ne' two_ne_zero]
      ring
    rw [e, avg_add, avg_add, avg_const, avg_add]
    have h1 := h.atom x hl A
    have h3 := h.row x hl A
    rw [mul_add, mul_add, mul_add]
    linarith
  have hsum := sum_le_sum fun x hx => sum_le_sum fun A (_ : A ∈ (univ : Finset R)) => hrow x hx A
  have hres : ((∑ x ∈ legal G, ∑ A, ∑ a, L.moveSum (A, a) x : ℤ) : ℝ) ≤
      RR * UNIT * ∑ x ∈ legal G, ∑ A, avg (L.T A) (L.tax x A) := by
    rw [sum_comm, sum_comm (s := legal G) (t := univ) (f := fun x A => avg (L.T A) (L.tax x A)),
      mul_sum]
    push_cast
    refine sum_le_sum fun A _ => ?_
    have := h.restore A
    push_cast at this
    exact this
  have hT := h.total
  have hT' :
      ((GROUP * RR * (Fintype.card R * (legal G).card : ℕ) + RR * ∑ x ∈ legal G, ∑ A,
      L.rowBias x A : ℤ) : ℝ) ≤
      ((∑ x ∈ legal G, ∑ v, ((if Sel x v then L.atomSum v x else 0) + L.moveSum v x) : ℤ) : ℝ) := by
    exact_mod_cast hT
  have hv : ∀ x : Choice R, ∑ v, ((if Sel x v then L.atomSum v x else 0) + L.moveSum v x) =
      ∑ A, (L.atomSum (A, x A) x + ∑ a, L.moveSum (A, a) x) := by
    intro x
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_add_distrib]
    congr 1
    have : ∀ a, (if Sel x (A, a) then L.atomSum (A, a) x else 0) = if x A =
        a then L.atomSum (A, a) x else 0 :=
      fun a => if_congr Iff.rfl rfl rfl
    simp only [this, sum_ite_eq, mem_univ, ite_true]
  simp only [hv] at hT'
  have hs : ∑ x ∈ legal G, ∑ A : R,
      RR * UNIT * avg (L.T A) (fun E => Real.log (L.rho A E x) + Real.log (L.c A E x) + 1
      - L.c A E x * L.g A E x) ≤ RR * UNIT * (count G * Real.log (count G)) := by
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hbig := hsum.trans hs
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hcard,
    ← mul_sum] at hbig
  push_cast at hT' hbig hres
  simp only [sum_add_distrib, hcard] at hT'
  -- everything is a multiple of `RR * count G`
  have key : (RR : ℝ) * count G *
      (UNIT * (Fintype.card R * Real.log 2) + (GROUP - 10000) * Fintype.card R) ≤
      RR * count G * (UNIT * Real.log (count G)) := by
    nlinarith
  have key2 := le_of_mul_le_mul_left key (by positivity)
  have hG : (GROUP : ℝ) = 53350000000 := by unfold GROUP; norm_num
  have hUv : (UNIT : ℝ) = 1000000000000 := by unfold UNIT; norm_num
  rw [hG, hUv] at key2
  linarith

/-- For at least thirteen rows this exceeds `(1 + 2 ^ (-13)) * 2 ^ (n + 1)`. -/
theorem Checks.large (h : L.Checks) (hn : 13 ≤ Fintype.card R) : ¬ Equality.Near G := by
  intro hN
  have h1 : (0 : ℝ) < count G := by exact_mod_cast count_pos G
  have h2 : (count G : ℝ) ≤ (1 + 1 / 8192) * 2 ^ (Fintype.card R + 1) := by
    have : (8192 * count G : ℝ) < 8193 * 2 ^ (Fintype.card R + 1) := by exact_mod_cast hN
    linarith
  have h3 := Real.log_le_log h1 h2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 8192 by norm_num)
  have h5 := h.log_count
  have h6 : (13 : ℝ) ≤ Fintype.card R := by exact_mod_cast hn
  have h7 := Real.log_two_lt_d9
  push_cast at h3
  linarith

end Layout

/-- What remains: a layout with all the checks for every stable reduced graph with at least thirteen
rows. -/
theorem largeStrict_of_checks
    (h : ∀ (R : Type) [Fintype R] (G : Graph R), 13 ≤ Fintype.card R →
      Stable G → Reduced G → ∃ L : Layout G, L.Checks) : LargeStrict :=
  fun R _ G hn hst hred => (h R G hn hst hred).elim fun _ hL => hL.large hn

end DegreeTwo.Entropy
