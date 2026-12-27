module
public import Budget
@[expose] public section
noncomputable section
namespace SixLight
open Finset TwoInequalities Five
open FreeLabel hiding count
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ}

/-- Charge to the first nonblank draw, using x before y. If the first draw
is z and the second survives, this overcharges by r_x(z) times the surviving
mass at y. -/
theorem point (sys : IsSystem G m) (x y : V L) {D T : Finset R} (h : D ⊆ T) :
    ((D.card : ℝ) - 1) * C (deg G m T x) (deg G m T y) ≤
      ∑ z ∈ D, C (deg G m (T.erase z) x) (deg G m (T.erase z) y) := by
  let q := fun z ↦ r G m x z + (1 - deg G m T x) * r G m y z
  have total : ∑ z ∈ D, q z ≤ C (deg G m T x) (deg G m T y) := by
    have hq : ∑ z ∈ D, q z ≤ ∑ z ∈ T, q z := sum_le_sum_of_subset_of_nonneg h fun z _ _ ↦
      add_nonneg (r0 sys x z) (mul_nonneg (sub_nonneg.mpr (deg1 sys T x)) (r0 sys y z))
    refine hq.trans ?_
    unfold q C
    rw [sum_add_distrib, ← mul_sum]
    unfold deg
    exact le_of_eq (by ring)
  have pay : ∑ z ∈ D, (C (deg G m T x) (deg G m T y) - q z) ≤
      ∑ z ∈ D, C (deg G m (T.erase z) x) (deg G m (T.erase z) y) := by
    refine sum_le_sum fun z hz ↦ ?_
    have split (v : V L) : deg G m T v = r G m v z + deg G m (T.erase z) v :=
      (add_sum_erase T _ (h hz)).symm
    unfold q C
    rw [split x, split y]
    linarith only [mul_nonneg (r0 sys x z) (deg0 sys (T.erase z) y)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at pay
  linarith only [pay, total]

/-- All surviving deletions of a fixed pair. No cardinality or lightness
hypothesis is needed for retention. -/
theorem retain (sys : IsSystem G m) (S P : Finset R) (h : P ⊆ S) (i j : R) :
    (((rest P i j).card : ℝ) - 1) * corr G m S i j ≤
      ∑ z ∈ rest P i j, corr G m (S.erase z) i j := by
  have sub : rest P i j ⊆ rest S i j :=
    erase_subset_erase _ (erase_subset_erase _ h)
  have he (z : R) : rest (S.erase z) i j = (rest S i j).erase z := by
    unfold rest
    ext a
    simp only [mem_erase]
    tauto
  have aux := Jmono sys i j
    (f := fun x y ↦ (((rest P i j).card : ℝ) - 1) *
      C (deg G m (rest S i j) x) (deg G m (rest S i j) y))
    (g := fun x y ↦ ∑ z ∈ rest P i j, C (deg G m ((rest S i j).erase z) x)
      (deg G m ((rest S i j).erase z) y))
    (fun _ _ ↦ point sys _ _ sub)
  simp only [corr, J, he]
  simp only [J, mul_sum, Isum, mul_left_comm (conflict G _ _)
    (((rest P i j).card : ℝ) - 1), Il] at aux
  exact aux

#check retain
#print axioms retain

def u (P : Finset R) (i j : R) : ℝ :=
  (if i ∈ P then 1 else 0) + (if j ∈ P then 1 else 0)

omit [Fintype R] in
lemma card_outside (P : Finset R) {i j : R} (hne : i ≠ j) :
    ((rest P i j).card : ℝ) = P.card - u P i j := by
  have step (T : Finset R) (a : R) :
      ((T.erase a).card : ℝ) = T.card - (if a ∈ T then 1 else 0 : ℝ) := by
    by_cases ha : a ∈ T
    · have h : ((T.erase a).card : ℝ) + 1 = T.card := by
        exact_mod_cast card_erase_add_one ha
      rw [ite_eq_left ha]
      linarith
    · simp [ha]
  unfold rest u
  rw [step, step]
  simp only [mem_erase, and_iff_right hne.symm]
  ring

/-- The signed link term from the matching expansion plus all surviving
corrections. In particular this holds on every light link. -/
theorem light (sys : IsSystem G m) (six : Fintype.card R = 6)
    (P : Finset R) (hk : P.card = 4 ∨ P.card = 5) {i j : R} (hne : i ≠ j) :
    (u P i j - 1) * c (link G m i j) - 3 * loss G m univ i j ≤
      (2 * u P i j - P.card) * c (link G m i j) +
      ∑ z ∈ rest P i j, corr G m (univ.erase z) i j := by
  have small : (rest P i j).card ≤ 4 := by
    have hs := card_le_card (erase_subset_erase j (erase_subset_erase i (subset_univ P)))
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, six] at hs
    exact hs
  have large : 1 ≤ (rest P i j).card := by
    unfold rest
    have h₁ := pred_card_le_card_erase (s := P) (a := i)
    have h₂ := pred_card_le_card_erase (s := P.erase i) (a := j)
    omega
  have low : 0 ≤ ((rest P i j).card : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast large)
  have high : ((rest P i j).card : ℝ) ≤ 4 := by exact_mod_cast small
  have h := mul_le_mul_of_nonneg_left (credit sys (mem_univ i) (mem_univ j)) low
  have b := mul_le_mul_of_nonneg_right high (loss0 sys univ i j)
  have t := retain sys univ P (subset_univ P) i j
  rw [card_outside P hne] at h b t
  linarith only [h,b,t]

#check light
#print axioms light

/-- The two contributions before the wedge prices are charged. -/
def net (P : Finset R) (i j : R) (e : ℝ) :=
  (u P i j - 1) * max 0 (e * (1-e)) +
    (P.card - 2 * u P i j) * (e * max 0 (e-1))

theorem both (sys : IsSystem G m) (six : Fintype.card R = 6)
    (P : Finset R) (hk : P.card = 4 ∨ P.card = 5) {i j : R} (hne : i ≠ j) :
    net P i j (link G m i j) - 3 * loss G m univ i j ≤
      (2 * u P i j - P.card) * c (link G m i j) +
      ∑ z ∈ rest P i j, corr G m (univ.erase z) i j := by
  unfold net
  rcases le_total (link G m i j) 1 with h | h
  · rw [max_eq_right (mul_nonneg (link_nonneg sys.nonneg i j) (sub_nonneg.mpr h)),
      max_eq_left (sub_nonpos.mpr h), mul_zero, mul_zero, add_zero,
      show link G m i j * (1 - link G m i j) = c (link G m i j) by unfold c; ring]
    exact light sys six P hk hne
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (link_nonneg sys.nonneg i j)
      (sub_nonpos.mpr h)), max_eq_right (sub_nonneg.mpr h)]
    have hn : 0 ≤ ∑ z ∈ rest P i j, corr G m (univ.erase z) i j :=
      sum_nonneg fun _ _ ↦ corr0 sys _ _ _
    unfold c
    linarith only [hn, loss0 sys univ i j]

#print axioms both

lemma swap (P : Finset R) (f : R → R → ℝ) :
    (∑ i, ∑ z ∈ P.erase i, f i z) = ∑ z ∈ P, ∑ i ∈ univ.erase z, f i z := by
  simp only [← filter_ne', sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun i _ ↦ by simp only [ne_comm]

lemma regroup (P : Finset R) (f : R → R → R → ℝ) :
    (∑ i, ∑ j, ∑ z ∈ rest P i j, f z i j) =
    ∑ z ∈ P, ∑ i ∈ univ.erase z, ∑ j ∈ univ.erase z, f z i j := by
  unfold rest
  refine Eq.trans (sum_congr rfl fun i _ ↦ swap (P.erase i) (fun j z ↦ f z i j)) ?_
  exact swap P (fun i z ↦ ∑ j ∈ univ.erase z, f z i j)

/-- Full link part of the grouped estimate (4), before charging stars.
E takes half the ordered sum. All three pair integrands vanish on the diagonal. -/
theorem aggregate (sys : IsSystem G m) (six : Fintype.card R = 6)
    (P : Finset R) (hk : P.card = 4 ∨ P.card = 5) :
    E (fun i j ↦ net P i j (linkMass G m i j)) univ -
      3 * (∑ i, (d (linkMass G m) univ i - (d (linkMass G m) univ i)^2 / 2)) ≤
    E (fun i j ↦ (2 * u P i j - P.card) * c (linkMass G m i j)) univ +
      ∑ z ∈ P, E (corr G m (univ.erase z)) (univ.erase z) := by
  rw [linkMass_eq]
  have entry (i j : R) :
      net P i j (link G m i j) - 3 * loss G m univ i j ≤
        (2 * u P i j - P.card) * c (link G m i j) +
        ∑ z ∈ rest P i j, corr G m (univ.erase z) i j := by
    by_cases h : i = j
    · subst j
      simp [net, c, link_self, (diag (G := G) (m := m) (S := univ) i).2,
        show ∀ z, corr G m (univ.erase z) i i = 0 from fun z ↦ (diag i).1]
    exact both sys six P hk h
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ entry i j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  rw [regroup P (fun z i j ↦ corr G m (univ.erase z) i j)] at h
  simp only [E, d, ← sum_div]
  have hl := loss_bound sys univ
  unfold d at hl
  linarith only [h,hl]

#check aggregate
#print axioms aggregate

/-- Five selections with one endpoint selected attain the largest charge.
All outside deletions are then present, so the coefficient really is three. -/
theorem boundary :
    let P : Finset (Fin 6) := univ.erase 0
    P.card = 5 ∧ u P 0 1 = 1 ∧ ((rest P 0 1).card : ℝ) - 1 = 3 := by
  intro P
  have hp : P.card = 5 := by rw [show P = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hu : u P 0 1 = 1 := by norm_num [u, P]
  exact ⟨hp, hu, by rw [card_outside P (by decide : (0 : Fin 6) ≠ 1), hp, hu]; norm_num⟩

#print axioms boundary

namespace Free
abbrev Lab (_ : Fin 6) := Unit
def mass (_ : V Lab) : ℝ := 2

/-- A genuine system attaining equality in retention for every selection. -/
theorem equality (P : Finset (Fin 6)) (i j : Fin 6) :
    IsSystem ⊥ mass ∧
    (((rest P i j).card : ℝ) - 1) * corr ⊥ mass univ i j =
      ∑ z ∈ rest P i j, corr ⊥ mass (univ.erase z) i j := by
  constructor
  · refine ⟨fun _ ↦ by norm_num [mass], fun i ↦ ?_, fun v ↦ ?_⟩
    · simp [Lab, mass]
    · simp
  · simp [corr, J, I, FreeLabel.conflict]
end Free
#print axioms Free.equality
end SixLight
