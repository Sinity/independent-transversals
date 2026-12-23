module

public import OneFreeRow.Tree
public import Mathlib.Data.Set.Card
import OneFreeRow.FewRows
import OneFreeRow.Scalar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One free row

One row may conflict with all other rows. In the graph of the other rows, every component has at
most three rows or is a tree. Fix a label `y` of the free row and delete its neighbours. Labels have
mass `1 / d`, so at most the mass `1` is deleted. For each component there is a function `X` with
sum at least `0` over all `y`, such that at least `2 ^ X y` choices remain. So the product over the
components is at least `1` on average.
-/

public section

namespace OneFreeRow

open Finset

private theorem sum_ite_eq_ncard {α : Type*} [Fintype α] (p : α → Prop) {inst : DecidablePred p} :
    ∑ a, (if p a then (1 : ℝ) else 0) = {a | p a}.ncard := by
  rw [sum_boole, ← Set.ncard_coe_finset, coe_filter_univ]

variable {R V : Type*} [Fintype R] [Fintype V] {d : ℕ}

open scoped Classical in
/-- The other rows, after the neighbours of the label `y` of the free row are deleted. -/
private noncomputable def afterDeletion (d : ℕ) (c : V → R → V → Prop) (y : V) : Rows R V where
  m r v := if c y r v then 0 else 1 / d
  g _ _ := 1
  ρ _ _ := 0
  a _ := 0

section

variable (hd : 0 < d) (hV : Fintype.card V = 2 * d) {K : R → V → R → V → Prop}
  {c : V → R → V → Prop}
include hd hV

omit [Fintype R] in
private theorem sum_mass (y : V) (r : R) :
    ∑ v, (afterDeletion d c y).m r v = 2 - ({v | c y r v}.ncard : ℝ) / d := by
  classical
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∀ v, (afterDeletion d c y).m r v = 1 / d - 1 / d * (if c y r v then 1 else 0) := by
    intro v
    simp only [afterDeletion]
    split_ifs <;> ring
  simp only [h, sum_sub_distrib, ← mul_sum, sum_ite_eq_ncard, sum_const, card_univ, hV,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

omit [Fintype R] [Fintype V] hV in
private theorem mass_mem (y : V) (r : R) (v : V) :
    0 ≤ (afterDeletion d c y).m r v ∧ (afterDeletion d c y).m r v ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [afterDeletion]
  split_ifs
  exacts [⟨le_rfl, by positivity⟩, ⟨by positivity, le_rfl⟩]

omit [Fintype R] hV in
private theorem nbr_le (y : V) (r : R) (v : V) (s : R) :
    (afterDeletion d c y).nbr K r v s ≤ ({w | K r v s w}.ncard : ℝ) / d := by
  classical
  calc _ ≤ ∑ w, 1 / (d : ℝ) * (if K r v s w then 1 else 0) := by
        refine sum_le_sum fun w _ ↦ ?_
        have h : 1 - free K r v s w = if K r v s w then 1 else 0 := by
          unfold free; split_ifs <;> norm_num
        rw [h]
        exact mul_le_mul_of_nonneg_right (mass_mem hd y s w).2 (by split_ifs <;> norm_num)
    _ = _ := by rw [← mul_sum, sum_ite_eq_ncard]; ring

omit [Fintype V] hd hV in
private theorem ncard_prod_eq_sum [Finite V] (p : R → V → Prop) :
    {q : R × V | p q.1 q.2}.ncard = ∑ r, {v | p r v}.ncard := by
  classical
  have := Fintype.ofFinite V
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
  rw [Fintype.sum_prod_type]

variable (hdeg : ∀ r v, {q : R × V | K r v q.1 q.2}.ncard + {y | c y r v}.ncard ≤ d)
  (hdeg₀ : ∀ y, {q : R × V | c y q.1 q.2}.ncard ≤ d)
include hdeg hdeg₀

omit [Fintype R] hdeg hdeg₀ in
private theorem deficit_eq (y : V) (r : R) :
    (afterDeletion d c y).deficit r = ({v | c y r v}.ncard : ℝ) / d := by
  rw [Rows.deficit, sum_mass hd hV]
  simp only [afterDeletion]
  ring

private theorem valid_afterDeletion (y : V) (A : Finset R) : (afterDeletion d c y).Valid K A := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun r v ↦ (mass_mem hd y r v).1, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun r ↦ ?_, fun r _ v ↦ ?_, fun r _ ↦ .inl ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
  · rw [sum_mass hd hV]
    have : (0 : ℝ) ≤ ({v | c y r v}.ncard : ℝ) / d := by positivity
    linarith
  · change 0 + _ ≤ _
    rw [zero_add]
    refine (sum_le_sum fun s _ ↦ nbr_le hd y r v s).trans
      ((sum_le_univ_sum_of_nonneg fun s ↦ by positivity).trans ?_)
    rw [← sum_div, div_le_one hd', ← Nat.cast_sum, ← ncard_prod_eq_sum fun s w ↦ K r v s w]
    exact_mod_cast (Nat.le_add_right _ _).trans (hdeg r v)
  · refine (sum_le_univ_sum_of_nonneg fun r ↦ ?_).trans ?_
    · rw [deficit_eq hd hV]; positivity
    · simp only [deficit_eq hd hV]
      rw [← sum_div, div_le_one hd', ← Nat.cast_sum, ← ncard_prod_eq_sum fun r v ↦ c y r v]
      exact_mod_cast hdeg₀ y

omit hd hV hdeg hdeg₀ in
/-- The weighted count is the number of choices, divided by `dⁿ`. -/
private theorem total_afterDeletion [DecidableEq R] (y : V) (u : V → ℝ) :
    total K univ ((afterDeletion d c y).density univ u)
      = (1 / (d : ℝ)) ^ Fintype.card R *
        ({x : R → V | (∀ r, ¬ c y r (x r)) ∧ ∀ r s, ¬ K r (x r) s (x s)}.ncard : ℝ) := by
  classical
  rw [← sum_ite_eq_ncard _ (inst := Classical.decPred _), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Rows.density, mem_univ, ite_true, afterDeletion, mul_one, true_implies]
  by_cases h1 : ∀ r, ¬ c y r (x r)
  · rw [prod_congr rfl fun r _ ↦ ite_eq_right (h1 r), prod_const, card_univ]
    simp only [h1, not_false_eq_true, implies_true, true_and]
  · obtain ⟨r, hr⟩ := not_forall_not.mp h1
    have h0 : ∏ r, (if c y r (x r) then (0 : ℝ) else 1 / d) = 0 :=
      prod_eq_zero (mem_univ r) (by rw [ite_eq_left hr])
    rw [h0, zero_mul, ite_eq_right fun h ↦ h1 h.1, mul_zero]

/-- The conflicts between two rows after the deletion are among those before it. -/
private theorem link_le (y : V) (r s : R) :
    (afterDeletion d c y).link K r s ≤ (∑ v, ({w | K r v s w}.ncard : ℝ)) / d ^ 2 := by
  have hvalid := valid_afterDeletion hd hV hdeg hdeg₀ y univ
  calc _ ≤ ∑ v, 1 / (d : ℝ) * (({w | K r v s w}.ncard : ℝ) / d) :=
        sum_le_sum fun v _ ↦ mul_le_mul (mass_mem hd y r v).2 (nbr_le hd y r v s)
          (hvalid.nbr_nonneg r v s) (by positivity)
    _ = _ := by rw [← mul_sum, ← sum_div]; field_simp

omit hdeg₀ in
/-- The conflicts of the row `r` with the rows of `A` and with the free row. -/
private theorem row_le (A : Finset R) (r : R) :
    d * ∑ s ∈ A, (∑ v, ({w | K r v s w}.ncard : ℝ)) / d ^ 2
      + ∑ y, (afterDeletion d c y).deficit r ≤ 2 * d := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ y, ({v | c y r v}.ncard : ℝ) = ∑ v, ({y | c y r v}.ncard : ℝ) := by
    simp only [← sum_ite_eq_ncard]
    exact sum_comm
  have h2 : ∑ s ∈ A, ∑ v, ({w | K r v s w}.ncard : ℝ) + ∑ v, ({y | c y r v}.ncard : ℝ)
      ≤ 2 * d * d := by
    rw [sum_comm, ← sum_add_distrib]
    calc _ ≤ ∑ _v : V, (d : ℝ) := sum_le_sum fun v _ ↦ by
          have h3 := hdeg r v
          rw [ncard_prod_eq_sum fun s w ↦ K r v s w] at h3
          have h4 := sum_le_univ_sum_of_nonneg (s := A) fun s ↦ Nat.zero_le {w | K r v s w}.ncard
          exact_mod_cast (Nat.add_le_add_right h4 _).trans h3
      _ = _ := by simp [hV]
  simp only [deficit_eq hd hV]
  rw [← sum_div, ← sum_div, h1]
  have h3 : (d : ℝ) * ((∑ s ∈ A, ∑ v, ({w | K r v s w}.ncard : ℝ)) / d ^ 2)
      = (∑ s ∈ A, ∑ v, ({w | K r v s w}.ncard : ℝ)) / d := by field_simp
  rw [h3, ← add_div, div_le_iff₀ hd']
  exact h2

/-- **One component.** The count is at least `2 ^ X y`, where the sum of `X` is at least `0`. -/
private theorem exists_exponent [DecidableEq R] (hK : ∀ {r v s w}, K r v s w → K s w r v)
    {H : SimpleGraph R} (hKH : ∀ {r v s w}, K r v s w → H.Adj r s) {u : V → ℝ} (hu0 : ∀ v, 0 ≤ u v)
    (hu : ∑ v, u v = 1) {A : Finset R} (h0 : A.Nonempty)
    (hA : #A ≤ 3 ∨ (H.induce (A : Set R)).IsAcyclic) :
    ∃ X : V → ℝ, 0 ≤ ∑ y, X y ∧
      ∀ y, (2 : ℝ) ^ X y ≤ total K A ((afterDeletion d c y).density A u) := by
  have hvalid := fun y ↦ valid_afterDeletion hd hV hdeg hdeg₀ y A
  by_cases h23 : #A = 2 ∨ #A = 3
  · -- Few rows: the exponent takes the mass of all conflicts into account.
    set E : ℝ := ∑ r ∈ A, ∑ s ∈ A, (∑ v, ({w | K r v s w}.ncard : ℝ)) / d ^ 2 with hE
    refine ⟨fun y ↦ #A - ∑ r ∈ A, (afterDeletion d c y).deficit r - E / 2, ?_, fun y ↦ ?_⟩
    · have h1 := sum_le_sum fun r (_ : r ∈ A) ↦ row_le hd hV hdeg A r
      rw [sum_add_distrib, ← mul_sum, ← hE, sum_comm, sum_const, nsmul_eq_mul] at h1
      simp only [sum_sub_distrib, sum_const, card_univ, hV, nsmul_eq_mul]
      push_cast
      linarith
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        ((hvalid y).two_rpow_le_total hK (fun h ↦ (hKH h).ne) (fun _ _ ↦ rfl) hu0 hu h23)
      have h1 : ∑ r ∈ A, ∑ s ∈ A, (afterDeletion d c y).link K r s ≤ E :=
        sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ link_le hd hV hdeg hdeg₀ y r s
      linarith
  · -- A tree: the exponent is nonnegative for every `y`.
    push Not at h23
    have hacyclic : (H.induce (A : Set R)).IsAcyclic := by
      rcases hA with hA | hA
      · have h1 : #A ≤ 1 := by lia
        have : Subsingleton (A : Set R) :=
          (Set.subsingleton_coe _).mpr fun a ha b hb ↦ card_le_one.mp h1 a ha b hb
        exact .of_subsingleton
      · exact hA
    refine ⟨fun y ↦ 1 - ∑ r ∈ A, (afterDeletion d c y).deficit r, sum_nonneg fun y _ ↦ ?_,
      fun y ↦ ?_⟩
    · linarith [(hvalid y).sum_deficit_le]
    · have h1 : 0 ≤ ∑ r ∈ A, (afterDeletion d c y).deficit r :=
        sum_nonneg fun r _ ↦ (hvalid y).deficit_nonneg r
      have h2 := (hvalid y).two_sub_le_total_of_component hacyclic hK hKH hu0 hu
        (fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) h0 h23.1
      have h3 := two_rpow_le_one_add (y := 1 - ∑ r ∈ A, (afterDeletion d c y).deficit r)
        (by linarith [(hvalid y).sum_deficit_le]) (by linarith)
      exact h3.trans (by linarith)

/-- **One free row.** In the graph `H` of the other rows, every component has at most three rows or
is a tree. -/
theorem two_mul_pow_le_ncard (hK : ∀ {r v s w}, K r v s w → K s w r v) {H : SimpleGraph R}
    (hH : ∀ C : H.ConnectedComponent, C.supp.ncard ≤ 3 ∨ (H.induce C.supp).IsAcyclic)
    (hKH : ∀ {r v s w}, K r v s w → H.Adj r s) :
    2 * d ^ (Fintype.card R + 1) ≤
      {p : V × (R → V) | (∀ r, ¬ c p.1 r (p.2 r)) ∧ ∀ r s, ¬ K r (p.2 r) s (p.2 s)}.ncard := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set N : V → ℕ := fun y ↦
    {x : R → V | (∀ r, ¬ c y r (x r)) ∧ ∀ r s, ¬ K r (x r) s (x s)}.ncard with hN
  have hsum : {p : V × (R → V) | (∀ r, ¬ c p.1 r (p.2 r)) ∧
      ∀ r s, ¬ K r (p.2 r) s (p.2 s)}.ncard = ∑ y, N y :=
    ncard_prod_eq_sum fun (y : V) (x : R → V) ↦
      (∀ r, ¬ c y r (x r)) ∧ ∀ r s, ¬ K r (x r) s (x s)
  rw [hsum]
  let u : V → ℝ := fun _ ↦ 1 / (2 * d)
  have hu0 : ∀ v, 0 ≤ u v := fun _ ↦ by simp only [u]; positivity
  have hu : ∑ v, u v = 1 := by
    simp only [u, sum_const, card_univ, hV, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  -- It suffices to bound the average of the weighted counts.
  suffices h : (2 * d : ℝ) ≤ ∑ y, total K univ ((afterDeletion d c y).density univ u) by
    simp only [total_afterDeletion, ← mul_sum, one_div, inv_pow] at h
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    have h' : (2 * (d : ℝ) ^ (Fintype.card R + 1)) ≤ ∑ y, (N y : ℝ) := by
      rw [pow_succ']; linarith
    exact_mod_cast h'
  -- The rows of a component.
  have := Fintype.ofFinite H.ConnectedComponent
  let A : H.ConnectedComponent → Finset R := fun C ↦ {r | H.connectedComponentMk r = C}
  have hAC : ∀ C, (A C : Set R) = C.supp := fun C ↦ by
    ext r; simp [A, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hX : ∀ C, ∃ X : V → ℝ, 0 ≤ ∑ y, X y ∧
      ∀ y, (2 : ℝ) ^ X y ≤ total K (A C) ((afterDeletion d c y).density (A C) u) := fun C ↦ by
    refine exists_exponent hd hV hdeg hdeg₀ hK hKH hu0 hu ?_ ?_
    · obtain ⟨r, hr⟩ := Quot.exists_rep C
      exact ⟨r, (mem_filter_univ r).mpr hr⟩
    · rw [← Set.ncard_coe_finset, hAC]
      exact hH C
  choose X hX0 hX using hX
  have hprod : ∀ y, total K univ ((afterDeletion d c y).density univ u)
      = ∏ C, total K (A C) ((afterDeletion d c y).density (A C) u) := by
    intro y
    have h : (afterDeletion d c y).density univ u
        = fun r v ↦ (afterDeletion d c y).m r v * (afterDeletion d c y).g r v := by
      funext r v
      simp only [Rows.density, mem_univ, ite_true]
    rw [h]
    exact total_univ_eq_prod H.connectedComponentMk
      (fun h ↦ SimpleGraph.ConnectedComponent.sound (hKH h).reachable) hu _
  have hpoint : ∀ y, 1 + (∑ C, X C y) * Real.log 2
      ≤ total K univ ((afterDeletion d c y).density univ u) := by
    intro y
    refine (one_add_mul_log_two_le _).trans ?_
    rw [hprod, Real.rpow_sum_of_pos two_pos]
    exact prod_le_prod₀ (fun C _ ↦ (Real.rpow_pos_of_pos two_pos _).le) fun C _ ↦ hX C y
  refine le_trans ?_ (sum_le_sum fun y _ ↦ hpoint y)
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  have h1 : 0 ≤ (∑ C, ∑ y, X C y) * Real.log 2 :=
    mul_nonneg (sum_nonneg fun C _ ↦ hX0 C) (Real.log_nonneg one_le_two)
  have h2 : ∑ _y : V, (1 : ℝ) = 2 * d := by simp [hV]
  linarith

end

end OneFreeRow
