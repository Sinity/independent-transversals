module

public import NestedHalves.Main
public import UnusedClasses.Average

/-!
# Simple rows

A row is simple if it has two nested halves, or one partner, or two partners with conflicts of
weight at most `1 / 4` each. If one simple row is averaged, the others stay simple
(`IsSimple.average`). So all simple rows can be averaged, and then removed: `bound_of_simple`.
-/

@[expose] public noncomputable section
open Finset NestedHalves
open scoped Classical
namespace UnusedClasses

section
variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {A : ∀ r, Finset (L r)} {i l : R}
variable {α β : (Σ r, L r) → ℝ}

/-- All labels of the half `A i` have the same conflicts, and so have all other labels. -/
def IsConstant (t : (Σ r, L r) → (Σ r, L r) → ℝ) (A : ∀ r, Finset (L r)) (i : R) : Prop :=
  ∀ a b, (a ∈ A i ↔ b ∈ A i) → ∀ v, t ⟨i, a⟩ v = t ⟨i, b⟩ v

/-- The three kinds of simple rows. -/
def IsSimple (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (A : ∀ r, Finset (L r))
    (i : R) : Prop :=
  Nested t i (A i) ∨ (∃ j, ∀ a v, v.1 ≠ j → t ⟨i, a⟩ v = 0) ∨
    ∃ j k, j ≠ k ∧ (∀ a v, v.1 ≠ j → v.1 ≠ k → t ⟨i, a⟩ v = 0) ∧
      ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ j ≤ 1 / 4 ∧ ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ k ≤ 1 / 4

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem IsConstant.nested (h : IsConstant t A i) : Nested t i (A i) :=
  fun a b hab => Or.inl fun v => (h a b hab v).le

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem isConstant_average : IsConstant (average A t i α β) A i := by
  intro a b hab v
  simp only [average, ite_true, hab]

theorem average_mono (hs : Split w t i α β) (hl : l ≠ i) {a b : L l}
    (h : ∀ v, t ⟨l, a⟩ v ≤ t ⟨l, b⟩ v) (v : Σ r, L r) :
    average A t i α β ⟨l, a⟩ v ≤ average A t i α β ⟨l, b⟩ v := by
  simp only [average, hl, ite_false]
  split_ifs
  exacts [hs.left_mono _ _ rfl h, hs.right_mono _ _ rfl h, h v]

theorem IsConstant.average (h : IsConstant t A l) (hs : Split w t i α β) (hl : l ≠ i) :
    IsConstant (average A t i α β) A l := fun a b hab v =>
  le_antisymm (average_mono hs hl (fun v => (h a b hab v).le) v)
    (average_mono hs hl (fun v => (h a b hab v).ge) v)

theorem average_eq_zero (hs : Split w t i α β) (hl : l ≠ i) {P : R → Prop}
    (h : ∀ a v, P v.1 → t ⟨l, a⟩ v = 0) (a : L l) (v : Σ r, L r) (hv : P v.1) :
    UnusedClasses.average A t i α β ⟨l, a⟩ v = 0 := by
  by_cases hi : v.1 = i
  · have h2 := hs.add ⟨l, a⟩
    have h3 : load w t ⟨l, a⟩ i = 0 :=
      sum_eq_zero fun b _ => by rw [h a ⟨i, b⟩ (hi ▸ hv), mul_zero]
    have h4 := hs.left_nonneg ⟨l, a⟩
    have h5 := hs.right_nonneg ⟨l, a⟩
    simp only [UnusedClasses.average, hl, hi, ite_false, ite_true]
    split_ifs <;> linarith
  · rw [average_of_ne hl hi, h a v hv]

theorem IsSimple.average (h : IsSimple w t A l) (hs : Split w t i α β) (hl : l ≠ i)
    (hA : ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) (hA' : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2) :
    IsSimple w (UnusedClasses.average A t i α β) A l := by
  rcases h with h | ⟨j, h⟩ | ⟨j, k, hjk, h, hj, hk⟩
  · exact Or.inl fun a b hab => (h a b hab).imp (average_mono hs hl) (average_mono hs hl)
  · exact Or.inr (Or.inl ⟨j, average_eq_zero hs hl (P := (· ≠ j)) h⟩)
  · refine Or.inr (Or.inr ⟨j, k, hjk, fun a v h1 h2 => average_eq_zero hs hl
      (P := fun r => r ≠ j ∧ r ≠ k) (fun a v hv => h a v hv.1 hv.2) a v ⟨h1, h2⟩, ?_, ?_⟩)
    · simpa only [load_average hA hA' hs (u := ⟨l, _⟩) hl] using hj
    · simpa only [load_average hA hA' hs (u := ⟨l, _⟩) hl] using hk

theorem IsSimple.split (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t)
    (hA : ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) (hA' : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2)
    (h : IsSimple w t A i) : ∃ α β, Split w t i α β := by
  rcases h with h | ⟨j, h⟩ | ⟨j, k, hjk, h, hj, hk⟩
  exacts [⟨_, _, split_nested h0 ht hA hA' h⟩, ⟨_, _, split_one h0 ht h1 h⟩,
    ⟨_, _, split_two h0 ht h1 hjk h hj hk⟩]

variable [LinearOrder R]

/-- **Averaging all simple rows** `N`. The function `g` does not depend on these rows. -/
theorem exists_constant (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t)
    (hw : Rational w) (hr : ∀ u, Rational (t u)) {N : Finset R}
    (hA : ∀ i ∈ N, ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) (hN : ∀ i ∈ N, IsSimple w t A i)
    {g : (∀ r, L r) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgN : ∀ i ∈ N, ∀ x a, g (Function.update x i a) = g x) :
    ∀ M ⊆ N, ∃ t', Fractional w t' ∧ (∀ u, Rational (t' u)) ∧ (∀ i ∈ N, IsSimple w t' A i) ∧
      (∀ i ∈ M, IsConstant t' A i) ∧
      mean w (fun x => g x * free t' univ x) ≤ mean w fun x => g x * free t univ x := by
  intro M
  induction M using Finset.induction_on with
  | empty => exact fun _ => ⟨t, ht, hr, hN, by simp, le_rfl⟩
  | insert i M hi ih =>
    intro hM
    rw [insert_subset_iff] at hM
    obtain ⟨t', ht', hr', hN', hc, hle⟩ := ih hM.2
    have a1 := hA i hM.1
    have a2 : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2 := by
      have := sum_add_sum_compl (A i) fun a => w ⟨i, a⟩
      rw [h1, a1] at this
      linarith
    obtain ⟨α, β, hs⟩ := (hN' i hM.1).split h0 h1 ht' a1 a2
    refine ⟨average A t' i α β, average_fractional h0 ht' a1 a2 hs, average_rational hs hw hr',
      fun l hl => ?_, fun l hl => ?_,
      (mean_average_le h0 ht' a1 a2 hs h1 hg (hgN i hM.1)).trans hle⟩
    · rcases eq_or_ne l i with rfl | hli
      exacts [Or.inl isConstant_average.nested, (hN' l hl).average hs hli a1 a2]
    · rcases eq_or_ne l i with rfl | hli
      exacts [isConstant_average, (hc l (mem_of_mem_insert_of_ne hl hli)).average hs hli]

end

/-- **All rows are simple, except those in** `K`. -/
theorem bound_of_simple {R : Type} [Fintype R] [LinearOrder R] {L : R → Type} [∀ r, Fintype (L r)]
    {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {A : ∀ r, Finset (L r)}
    (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t)
    (hw : Rational w) (hr : ∀ u, Rational (t u)) {K : Finset R} (hK : RowBound #K)
    (hA : ∀ i ∉ K, ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) (hN : ∀ i ∉ K, IsSimple w t A i) :
    2 / 2 ^ Fintype.card R ≤ mean w (free t univ) := by
  obtain ⟨t', ht', hr', _, hc, hle⟩ := exists_constant (N := Kᶜ) (g := fun _ => 1) h0 h1 ht hw hr
    (fun i hi => hA i (mem_compl.mp hi)) (fun i hi => hN i (mem_compl.mp hi))
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl) Kᶜ (Subset.refl _)
  obtain ⟨t'', h2, h3, h4⟩ := eliminate h0 h1 hw K Kᶜ t' disjoint_compl_left ht' hr'
    (fun i hi => hA i (mem_compl.mp hi)) fun i hi => (hc i hi).nested
  have h5 := bound_on_rows h0 h1 h2 h3 K hK
  rw [union_comm, union_compl] at h4
  simp only [one_mul] at hle
  refine le_trans ?_ (h4.trans hle)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity))
  rw [← card_compl_add_card K, pow_add, one_div, inv_pow]
  field_simp

end UnusedClasses
