import FourRows.SixTests

/-!
# Splitting labels into independent twins

A split of a weighted graph on four rows has labels `V` of its own. Every label `v` is a part of a label
`part v` of the same row, two labels are adjacent if the labels they belong to are, and the masses of the
parts of a label add up to its mass. Rows and labels can be split differently. All counted quantities stay
the same.
-/

namespace FourRows

open Finset

section counts

variable {V : Type*} [Fintype V] [DecidableEq V] (row : V → Fin 4) (Adj : V → V → Prop)
  [DecidableRel Adj] (ν : V → ℝ)

/-- The counts of `Weighted.lean`, for any label type with masses that can depend on the row. -/
def sF : ℝ := ∑ f : Fin 4 → V, if (∀ i, row (f i) = i) ∧ ∀ i j, ¬ Adj (f i) (f j) then ∏ i, ν (f i) else 0

def sE : ℝ := ∑ x : V × V, if row x.1 < row x.2 ∧ Adj x.1 x.2 then ν x.1 * ν x.2 else 0

def sW : ℝ := ∑ x : V × V × V,
  if row x.2.1 < row x.2.2 ∧ Adj x.1 x.2.1 ∧ Adj x.1 x.2.2 then ν x.1 * ν x.2.1 * ν x.2.2 else 0

def sT : ℝ := ∑ x : V × V × V,
  if (row x.1 < row x.2.1 ∧ row x.2.1 < row x.2.2) ∧ Adj x.1 x.2.1 ∧ Adj x.1 x.2.2 ∧ Adj x.2.1 x.2.2
  then ν x.1 * ν x.2.1 * ν x.2.2 else 0

def sH : ℝ := ∑ x : V × V × V × V,
  if (Distinct (row x.1) (row x.2.1) (row x.2.2.1) (row x.2.2.2) ∧ row x.1 < row x.2.2.2) ∧
    Adj x.1 x.2.1 ∧ Adj x.2.1 x.2.2.1 ∧ Adj x.2.2.1 x.2.2.2 then
    ν x.1 * ν x.2.1 * ν x.2.2.1 * ν x.2.2.2 else 0

def sZ : ℝ := ∑ x : V × V × V × V,
  if (Distinct (row x.1) (row x.2.1) (row x.2.2.1) (row x.2.2.2) ∧ row x.1 = 0 ∧
    row x.2.1 < row x.2.2.2) ∧
    Adj x.1 x.2.1 ∧ Adj x.2.1 x.2.2.1 ∧ Adj x.2.2.1 x.2.2.2 ∧ Adj x.2.2.2 x.1 then
    ν x.1 * ν x.2.1 * ν x.2.2.1 * ν x.2.2.2 else 0

def sL : ℝ := ∑ f : Fin 4 → V,
  if (∀ i, row (f i) = i) ∧ ∀ i j, i ≠ j → Adj (f i) (f j) then ∏ i, ν (f i) else 0

noncomputable def sP : ℝ := sF row Adj ν - 2 - 2 * (4 - sE row Adj ν) - (sW row Adj ν - sT row Adj ν)

end counts

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {part : V → U} {ν : V → ℝ} {κ : U → ℝ}

theorem push_one (h : ∀ u, ∑ v with part v = u, ν v = κ u) (φ : U → ℝ) :
    ∑ v, ν v * φ (part v) = ∑ u, κ u * φ u := by
  rw [← sum_fiberwise univ part]
  refine sum_congr rfl fun u _ => ?_
  rw [← h u, sum_mul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem push_two (h : ∀ u, ∑ v with part v = u, ν v = κ u) (φ : U → U → ℝ) :
    ∑ a, ∑ b, ν a * ν b * φ (part a) (part b) = ∑ a, ∑ b, κ a * κ b * φ a b := by
  simp only [mul_assoc, ← mul_sum]
  simp only [push_one h (φ _)]
  exact push_one h fun a => ∑ b, κ b * φ a b

theorem push_three (h : ∀ u, ∑ v with part v = u, ν v = κ u) (φ : U → U → U → ℝ) :
    ∑ a, ∑ b, ∑ c, ν a * ν b * ν c * φ (part a) (part b) (part c) =
      ∑ a, ∑ b, ∑ c, κ a * κ b * κ c * φ a b c := by
  simp only [mul_assoc, ← mul_sum]
  simp only [push_one h (φ _ _)]
  have := push_two h fun a b => ∑ c, κ c * φ a b c
  simpa only [mul_assoc, ← mul_sum] using this

theorem push_four (h : ∀ u, ∑ v with part v = u, ν v = κ u) (φ : U → U → U → U → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ g, ν a * ν b * ν c * ν g * φ (part a) (part b) (part c) (part g) =
      ∑ a, ∑ b, ∑ c, ∑ g, κ a * κ b * κ c * κ g * φ a b c g := by
  simp only [mul_assoc, ← mul_sum]
  simp only [push_one h (φ _ _ _)]
  have := push_three h fun a b c => ∑ g, κ g * φ a b c g
  simpa only [mul_assoc, ← mul_sum] using this

theorem push_choice (h : ∀ u, ∑ v with part v = u, ν v = κ u) (φ : (Fin 4 → U) → ℝ) :
    ∑ f : Fin 4 → V, (∏ i, ν (f i)) * φ (part ∘ f) = ∑ g : Fin 4 → U, (∏ i, κ (g i)) * φ g := by
  rw [← sum_fiberwise univ fun f : Fin 4 → V => part ∘ f]
  refine sum_congr rfl fun g _ => ?_
  simp only [← h]
  rw [prod_univ_sum, sum_mul]
  refine sum_congr ?_ fun f hf => ?_
  · ext f
    simp [Fintype.mem_piFinset, funext_iff]
  · rw [show part ∘ f = g from funext fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2]

/-- Row of a part. -/
abbrev ro {α : Type*} (part : V → Fin 4 × α) (v : V) : Fin 4 := (part v).1

/-- Conflicts of parts. -/
abbrev ad {α : Type*} (G : SimpleGraph (Fin 4 × α)) (part : V → Fin 4 × α) (u v : V) : Prop :=
  G.Adj (part u) (part v)

section invariance

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]
  {μ : α → ℝ} {part : V → Fin 4 × α}

/-- One label per row, as a function to the labels. -/
theorem sum_rows (φ : (Fin 4 → Fin 4 × α) → ℝ) :
    ∑ g : Fin 4 → Fin 4 × α, (if ∀ i, (g i).1 = i then φ g else 0) =
      ∑ f : Fin 4 → α, φ fun i => (i, f i) := by
  rw [← sum_filter]
  refine sum_nbij' (fun g i => (g i).2) (fun f i => (i, f i)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun f _ => mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
  · exact fun g hg => funext fun i => Prod.ext ((mem_filter.mp hg).2 i).symm rfl
  · exact fun _ _ => rfl
  · intro g hg
    congr 1
    exact funext fun i => Prod.ext ((mem_filter.mp hg).2 i) rfl

variable (h : ∀ u, ∑ v with part v = u, ν v = μ u.2)
include h

theorem split_E : sE (ro part) (ad G part) ν = wE G μ := by
  have := push_two h fun a b => if a.1 < b.1 ∧ G.Adj a b then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  simpa only [ro, ad, sE, wE, Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := Fin 4 × α)]
    using this

theorem split_W : sW (ro part) (ad G part) ν = wW G μ := by
  have := push_three h fun a b c => if b.1 < c.1 ∧ G.Adj a b ∧ G.Adj a c then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  simpa only [ro, ad, sW, wW, Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := Fin 4 × α)]
    using this

theorem split_T : sT (ro part) (ad G part) ν = wT G μ := by
  have := push_three h fun a b c =>
    if (a.1 < b.1 ∧ b.1 < c.1) ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  simpa only [ro, ad, sT, wT, Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := Fin 4 × α)]
    using this

theorem split_H : sH (ro part) (ad G part) ν = wH G μ := by
  have := push_four h fun a b c g => if (Distinct a.1 b.1 c.1 g.1 ∧ a.1 < g.1) ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c g then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  simpa only [ro, ad, sH, wH, Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := Fin 4 × α)]
    using this

theorem split_Z : sZ (ro part) (ad G part) ν = wZ G μ := by
  have := push_four h fun a b c g => if (Distinct a.1 b.1 c.1 g.1 ∧ a.1 = 0 ∧ b.1 < g.1) ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c g ∧ G.Adj g a then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  simpa only [ro, ad, sZ, wZ, Fintype.sum_prod_type (α₁ := V), Fintype.sum_prod_type (α₁ := Fin 4 × α)]
    using this

theorem split_F : sF (ro part) (ad G part) ν = wF G μ := by
  have := push_choice h fun g => if (∀ i, (g i).1 = i) ∧ ∀ i j, ¬ G.Adj (g i) (g j) then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Function.comp_apply] at this
  simp only [sF, ro, ad]
  rw [ this, wF, ← sum_rows fun g => if ∀ i j, ¬ G.Adj (g i) (g j) then ∏ i, μ (g i).2 else 0]
  exact sum_congr rfl fun g _ => by rw [ite_and]

theorem split_L : sL (ro part) (ad G part) ν = wL G μ := by
  have := push_choice h fun g => if (∀ i, (g i).1 = i) ∧ ∀ i j, i ≠ j → G.Adj (g i) (g j) then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Function.comp_apply] at this
  simp only [sL, ro, ad]
  rw [ this, wL, ← sum_rows fun g => if ∀ i j, i ≠ j → G.Adj (g i) (g j) then ∏ i, μ (g i).2 else 0]
  exact sum_congr rfl fun g _ => by rw [ite_and]

theorem split_P : sP (ro part) (ad G part) ν = wP G μ := by
  rw [sP, wP, split_F G h, split_E G h, split_W G h, split_T G h]

end invariance

/-- **Splitting labels into independent twins** changes none of the counted quantities of the mixed class, so
all theorems on `Mix` hold for the split systems. -/
theorem Mix.split (X : Mix) {part : V → Fin 4 × (Fin X.n ⊕ Fin X.r)}
    (h : ∀ u, ∑ v with part v = u, ν v = mass u.2) :
    sP (ro part) (ad X.whole part) ν = X.P ∧ sE (ro part) (ad X.whole part) ν = X.E ∧ sW (ro part) (ad X.whole part) ν = X.W ∧ sT (ro part) (ad X.whole part) ν = X.T ∧ sH (ro part) (ad X.whole part) ν = X.H ∧
      sZ (ro part) (ad X.whole part) ν = X.Z ∧ sL (ro part) (ad X.whole part) ν = X.L :=
  ⟨split_P _ h, split_E _ h, split_W _ h, split_T _ h, split_H _ h, split_Z _ h, split_L _ h⟩

/-- The exact margin for split systems. -/
theorem Mix.margin_split (X : Mix) {part : V → Fin 4 × (Fin X.n ⊕ Fin X.r)}
    (h : ∀ u, ∑ v with part v = u, ν v = mass u.2) :
    sT (ro part) (ad X.whole part) ν + sZ (ro part) (ad X.whole part) ν - 6 * sL (ro part) (ad X.whole part) ν + (if X.r = 3 then 5 / 24 else 0) ≤ sP (ro part) (ad X.whole part) ν := by
  obtain ⟨hP, -, -, hT, -, hZ, hL⟩ := X.split h
  rw [hP, hT, hZ, hL]
  exact X.margin

end FourRows
