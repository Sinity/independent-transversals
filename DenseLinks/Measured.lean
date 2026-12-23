module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import DenseLinks.TwoRows
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Graphs with masses

All rows use the same finite type `V` of labels, and row `r` gives the label `v` the mass
`mass r v`, which may be `0`. The neighbours of each label of positive mass have total mass at
most `1/2`. We count independent transversals with positive weights `exp (u r v)`, and we look for
random independent transversals that choose every label with its mass and are not far from
independent choices. By Jensen's inequality such a law gives a lower bound for the weighted count.
-/

@[expose] public section

namespace DenseLinks

open Finset
open scoped Classical in
/-- Rows of labels with masses, where the neighbours of a label have mass at most `1/2`. -/
structure MeasuredGraph (R V : Type*) [Fintype R] [Fintype V] where
  /-- The mass of a label in a row. -/
  mass : R → V → ℝ
  /-- `adj r v s w`: label `v` of row `r` is adjacent to label `w` of row `s`. -/
  adj : R → V → R → V → Prop
  mass_nonneg : ∀ r v, 0 ≤ mass r v
  sum_mass : ∀ r, ∑ v, mass r v = 1
  symm : ∀ {r v s w}, adj r v s w → adj s w r v
  ne : ∀ {r v s w}, adj r v s w → r ≠ s
  sum_nbr_le : ∀ r v, 0 < mass r v →
    ∑ s, ∑ w, mass s w * (if adj r v s w then 1 else 0) ≤ 1 / 2

namespace MeasuredGraph

variable {R V : Type*} [Fintype R] [Fintype V] (G : MeasuredGraph R V)

open scoped Classical in
/-- The mass of the neighbours in row `s` of the label `v` of row `r`. -/
noncomputable def nbrMass (r : R) (v : V) (s : R) : ℝ :=
  ∑ w, G.mass s w * (if G.adj r v s w then 1 else 0)

theorem nbrMass_nonneg (r : R) (v : V) (s : R) : 0 ≤ G.nbrMass r v s :=
  sum_nonneg fun w _ ↦ mul_nonneg (G.mass_nonneg s w) (by split_ifs <;> norm_num)

/-- The mass of a transversal. -/
def massProd (x : R → V) : ℝ := ∏ r, G.mass r (x r)

theorem massProd_nonneg (x : R → V) : 0 ≤ G.massProd x :=
  prod_nonneg fun r _ ↦ G.mass_nonneg r (x r)

theorem mass_pos_of_massProd_pos {x : R → V} (h : 0 < G.massProd x) (r : R) :
    0 < G.mass r (x r) :=
  (G.mass_nonneg r (x r)).lt_of_ne' fun h0 ↦ h.ne' (prod_eq_zero (mem_univ r) h0)

/-- The transversal `x` contains no two adjacent labels. -/
def Indep (x : R → V) : Prop := ∀ r s, ¬ G.adj r (x r) s (x s)

/-- Some label of row `r` is adjacent to some label of row `s`, both of positive mass. -/
def Linked (r s : R) : Prop := ∃ v w, 0 < G.mass r v ∧ 0 < G.mass s w ∧ G.adj r v s w

/-- The labels of the two rows have neighbours in the other row of mass at least `x` and `y`,
with `x + y ≥ 1/2`. -/
def Dense (r s : R) : Prop :=
  ∃ x y : ℝ, 1 / 2 ≤ x + y ∧ (∀ v, 0 < G.mass r v → x ≤ G.nbrMass r v s) ∧
    ∀ w, 0 < G.mass s w → y ≤ G.nbrMass s w r

variable {G}

theorem Linked.symm {r s : R} : G.Linked r s → G.Linked s r :=
  fun ⟨v, w, hv, hw, h⟩ ↦ ⟨w, v, hw, hv, G.symm h⟩

theorem Linked.ne {r s : R} : G.Linked r s → r ≠ s := fun ⟨_, _, _, _, h⟩ ↦ G.ne h

open scoped Classical in
variable [DecidableEq R] (G) in
/-- The weighted count of independent transversals with weights `exp (u r v)`. -/
noncomputable def weight (u : R → V → ℝ) : ℝ :=
  ∑ x : R → V, G.massProd x * (if G.Indep x then Real.exp (∑ r, u r (x r)) else 0)

variable [DecidableEq R] (G) in
/-- The weighted count is at least `2⁻ᵏ` times the product over the rows of the geometric means
of the weights. -/
def GoodUpTo (k : ℕ) : Prop :=
  ∀ u : R → V → ℝ, Real.exp (∑ r, ∑ v, G.mass r v * u r v) ≤ 2 ^ k * G.weight u

/-- The mass of the neighbours of a label. -/
noncomputable def degree (G : MeasuredGraph R V) (r : R) (v : V) : ℝ := ∑ s, G.nbrMass r v s

/-- The mass of the pairs of adjacent labels, summed over all ordered pairs of rows. -/
noncomputable def conflict (G : MeasuredGraph R V) : ℝ :=
  ∑ r, ∑ v, G.mass r v * G.degree r v

theorem degree_le (G : MeasuredGraph R V) {r : R} {v : V} (hv : 0 < G.mass r v) :
    G.degree r v ≤ 1 / 2 := G.sum_nbr_le r v hv

theorem conflict_nonneg (G : MeasuredGraph R V) : 0 ≤ G.conflict :=
  sum_nonneg fun r _ ↦ sum_nonneg fun v _ ↦
    mul_nonneg (G.mass_nonneg r v) (sum_nonneg fun s _ ↦ G.nbrMass_nonneg r v s)

variable [DecidableEq R]

/-- `ρ` is the density, with respect to independent choices, of a random independent transversal
that chooses every label with its mass. -/
structure IsLaw (G : MeasuredGraph R V) (ρ : (R → V) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  sum_eq : ∑ x, G.massProd x * ρ x = 1
  marginal : ∀ r (h : V → ℝ), ∑ x, G.massProd x * ρ x * h (x r) = ∑ v, G.mass r v * h v
  indep : ∀ x, 0 < G.massProd x → ρ x ≠ 0 → G.Indep x

/-- The relative entropy of the law with density `ρ` with respect to independent choices. -/
noncomputable def information (G : MeasuredGraph R V) (ρ : (R → V) → ℝ) : ℝ :=
  ∑ x, G.massProd x * (ρ x * Real.log (ρ x))

/-- A random independent transversal as it arises from `n` merges. -/
def HasLaw (G : MeasuredGraph R V) (n : ℕ) : Prop :=
  ∃ ρ, G.IsLaw ρ ∧ (∀ x, ρ x ≤ 4 ^ n) ∧ G.information ρ ≤ n * Real.log 2 ∧
    G.information ρ ≤ n * (2 * Real.log 2 - 1) + 2 * (1 - Real.log 2) * G.conflict

theorem HasLaw.mono {n l : ℕ} (h : G.HasLaw n) (hnl : n ≤ l) : G.HasLaw l := by
  obtain ⟨ρ, hρ, h4, h1, h2⟩ := h
  have hc : (n : ℝ) ≤ l := by exact_mod_cast hnl
  refine ⟨ρ, hρ, fun x ↦ (h4 x).trans (pow_le_pow_right₀ (by norm_num) hnl), h1.trans ?_,
    h2.trans ?_⟩
  · nlinarith [half_le_log_two]
  · nlinarith [half_le_log_two]

theorem weight_nonneg (u : R → V → ℝ) : 0 ≤ G.weight u :=
  sum_nonneg fun x _ ↦ mul_nonneg (G.massProd_nonneg x) (by split_ifs <;> positivity)

theorem GoodUpTo.mono {k l : ℕ} (h : G.GoodUpTo k) (hkl : k ≤ l) : G.GoodUpTo l :=
  fun u ↦ (h u).trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two hkl) (weight_nonneg u)

/-- Averaging over transversals a quantity that depends on one coordinate only. -/
theorem sum_prod_mul_apply {p : R → V → ℝ} (hp : ∀ r, ∑ v, p r v = 1) (Q : R)
    (h : V → ℝ) : ∑ z : R → V, (∏ r, p r (z r)) * h (z Q) = ∑ v, p Q v * h v := by
  calc _ = ∑ z : R → V, ∏ r, p r (z r) * (if r = Q then h (z r) else 1) := by
        refine sum_congr rfl fun z _ ↦ ?_
        rw [prod_mul_distrib, prod_ite_eq' univ Q (fun r ↦ h (z r)), ite_eq_left (mem_univ Q)]
    _ = ∏ r, ∑ v, p r v * (if r = Q then h v else 1) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ r, if r = Q then ∑ v, p Q v * h v else 1 := by
        refine prod_congr rfl fun r _ ↦ ?_
        split_ifs with hr
        · rw [hr]
        · simp [hp]
    _ = _ := by simp

theorem sum_massProd (G : MeasuredGraph R V) : ∑ x, G.massProd x = 1 := by
  have h := prod_univ_sum (fun _ : R ↦ (univ : Finset V)) G.mass
  rw [Fintype.piFinset_univ] at h
  exact h.symm.trans (prod_eq_one fun r _ ↦ G.sum_mass r)

/-- In a graph without links the choices may be independent. -/
theorem hasLaw_zero_of_not_linked (h : ∀ r s, ¬ G.Linked r s) : G.HasLaw 0 := by
  refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simpa using G.sum_massProd, fun r u ↦ ?_,
    fun x hx _ r s hrs ↦ h r s ⟨_, _, G.mass_pos_of_massProd_pos hx r,
      G.mass_pos_of_massProd_pos hx s, hrs⟩⟩, by simp, by simp [information], ?_⟩
  · simpa [massProd] using sum_prod_mul_apply G.sum_mass r u
  · simpa [information] using mul_nonneg (by linarith [log_two_le_one]) G.conflict_nonneg

/-- **From a law to a count**, by Jensen's inequality. -/
theorem HasLaw.goodUpTo {n : ℕ} (h : G.HasLaw n) : G.GoodUpTo n := by
  classical
  obtain ⟨ρ, hρ, -, hinfo, -⟩ := h
  intro u
  have hmean : ∑ x, G.massProd x * ρ x * (∑ r, u r (x r) - Real.log (ρ x)) =
      ∑ r, ∑ v, G.mass r v * u r v - G.information ρ := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    simp only [hρ.marginal]
    simp only [information, mul_assoc]
  have hjensen := convexOn_exp.map_sum_le (t := univ) (w := fun x ↦ G.massProd x * ρ x)
    (p := fun x ↦ ∑ r, u r (x r) - Real.log (ρ x))
    (fun x _ ↦ mul_nonneg (G.massProd_nonneg x) (hρ.nonneg x)) hρ.sum_eq
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  rw [hmean] at hjensen
  have hle : ∑ x, G.massProd x * ρ x * Real.exp (∑ r, u r (x r) - Real.log (ρ x)) ≤
      G.weight u := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left_of_pos (G.massProd_nonneg x) fun hx ↦ ?_
    rcases (hρ.nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      split_ifs <;> positivity
    · rw [ite_eq_left (hρ.indep x hx h0.ne'), Real.exp_sub, Real.exp_log h0,
        mul_div_cancel₀ _ h0.ne']
  have hpow : Real.exp (n * Real.log 2) = 2 ^ n := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  calc _ = Real.exp (G.information ρ) *
        Real.exp (∑ r, ∑ v, G.mass r v * u r v - G.information ρ) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (n * Real.log 2) * G.weight u := by
        gcongr
        exact hjensen.trans hle
    _ = _ := by rw [hpow]
where
  /-- A nonnegative factor matters only where it is positive. -/
  mul_le_mul_of_nonneg_left_of_pos {a b c : ℝ} (ha : 0 ≤ a) (h : 0 < a → b ≤ c) :
      a * b ≤ a * c := by
    rcases ha.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (h h0) ha

end MeasuredGraph

end DenseLinks
