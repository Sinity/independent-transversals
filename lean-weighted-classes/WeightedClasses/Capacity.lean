module

public import WeightedClasses.Matching
public import WeightedClasses.Rook
public import WeightedClasses.Weights

/-!
# The capacity bound for weighted matchings

`capacity`: for a matrix `p` with row sums `1` and column sums at most `1`, the weight of all choices
of different columns is at least `geo w p` times `exp (-loss p)`. The loss is a sum over the
columns, of `cost s - ∑ i, cost (p i j)` with `s` the sum of the column and
`cost t = t + (1 - t) * log (1 - t)`. This is the entropy inequality for perfect graphs, for the
graph "same row or same column".
-/

@[expose] public noncomputable section
open Finset Real PerfectRows
open scoped Classical
namespace WeightedClasses

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- `t + (1 - t) * log (1 - t)`. -/
def cost (t : ℝ) : ℝ := t - negMulLog (1 - t)

/-- The loss of all columns. -/
def loss (p : ι → J → ℝ) : ℝ := ∑ j, (cost (∑ i, p i j) - ∑ i, cost (p i j))

/-- Tuples whose entries have the same value of `g`. -/
theorem sum_same {V κ : Type*} [Fintype V] [Fintype κ] (g : V → κ) (x : V → ℝ) {m : ℕ}
    (hm : 0 < m) : ∑ f : Fin m → V, (if ∀ a b, g (f a) = g (f b) then ∏ a, x (f a) else 0) =
      ∑ r, (∑ v with g v = r, x v) ^ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have h : ∀ r, (∑ v with g v = r, x v) ^ m =
      ∑ f : Fin m → V, if ∀ a, g (f a) = r then ∏ a, x (f a) else 0 := by
    intro r
    rw [sum_filter, Fintype.sum_pow]
    exact sum_congr rfl fun f _ => by rw [prod_ite_zero]; simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases h2 : ∀ a b, g (f a) = g (f b)
  · rw [ite_eq_left h2, sum_eq_single (g (f 0))]
    · rw [ite_eq_left fun a => h2 a 0]
    · exact fun r _ hr => ite_eq_right fun h3 => hr (h3 0).symm
    · exact fun h => absurd (mem_univ _) h
  · rw [ite_eq_right h2]
    exact (sum_eq_zero fun r _ => ite_eq_right fun h3 => h2 fun a b => (h3 a).trans (h3 b).symm).symm

omit [Fintype ι] [Fintype J] in
/-- A clique lies in one row or in one column. -/
theorem same_row_or_col {A : Set (ι × J)} (h : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (rook ι J).Adj u v) :
    (∀ u ∈ A, ∀ v ∈ A, u.1 = v.1) ∨ ∀ u ∈ A, ∀ v ∈ A, u.2 = v.2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, v, hv, h1⟩, ⟨u', hu', v', hv', h2⟩⟩ := hcon
  have key : ∀ a ∈ A, ∀ b ∈ A, a.1 ≠ b.1 → a.2 = b.2 := fun a ha b hb hab =>
    ((rook_adj.mp (h a ha b hb fun h' => hab (h' ▸ rfl))).2).resolve_left hab
  have huv := key u hu v hv h1
  have col : ∀ w ∈ A, w.2 = u.2 := by
    intro w hw
    by_cases h3 : w.1 = u.1
    · have h4 : w.1 ≠ v.1 := fun h5 => h1 (h3.symm.trans h5)
      exact (key w hw v hv h4).trans huv.symm
    · exact key w hw u hu h3
  exact h2 ((col u' hu').trans (col v' hv').symm)

theorem sum_row (x : ι × J → ℝ) (i : ι) : ∑ v with v.1 = i, x v = ∑ j, x (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single i]
  · simp
  · exact fun a _ ha => sum_eq_zero fun j _ => ite_eq_right ha
  · exact fun h => absurd (mem_univ _) h

theorem sum_col (x : ι × J → ℝ) (j : J) : ∑ v with v.2 = j, x v = ∑ i, x (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type_right, sum_eq_single j]
  · simp
  · exact fun a _ ha => sum_eq_zero fun i _ => ite_eq_right ha
  · exact fun h => absurd (mem_univ _) h

variable {p w : ι → J → ℝ}

theorem rook_poly (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (col : ∀ j, ∑ i, p i j ≤ 1) :
    Poly (rook ι J) fun v => p v.1 v.2 := by
  refine ⟨fun v => hp _ _, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  rcases same_row_or_col fun a ha b hb hab => hA ha hb hab with h | h
  · refine (sum_le_sum_of_subset_of_nonneg (t := {v : ι × J | v.1 = u.1})
      (fun v hv => mem_filter.mpr ⟨mem_univ v, h v hv u hu⟩) fun v _ _ => hp _ _).trans ?_
    rw [sum_row]
    exact (row _).le
  · refine (sum_le_sum_of_subset_of_nonneg (t := {v : ι × J | v.2 = u.2})
      (fun v hv => mem_filter.mpr ⟨mem_univ v, h v hv u hu⟩) fun v _ _ => hp _ _).trans ?_
    rw [sum_col]
    exact col _

theorem rook_tuples {m : ℕ} (hm : 0 < m) :
    tuples (rook ι J) Prod.fst (fun v => p v.1 v.2) m =
      ∑ j, ((∑ i, p i j) ^ m - ∑ i, p i j ^ m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 := sum_same (Prod.snd : ι × J → J) (fun v => p v.1 v.2) hm
  have h2 := sum_same (id : ι × J → ι × J) (fun v => p v.1 v.2) hm
  simp only [sum_col] at h1
  simp only [id_eq, sum_filter, sum_ite_eq', mem_univ, ite_true] at h2
  rw [Fintype.sum_prod_type_right] at h2
  rw [sum_sub_distrib, ← h1, ← h2, tuples, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases hc : ∀ a b, (f a).2 = (f b).2
  · by_cases hr : ∀ a b, (f a).1 = (f b).1
    · rw [ite_eq_right fun h : Multi _ _ f => h.2 hr, ite_eq_left hc,
        ite_eq_left fun a b => Prod.ext (hr a b) (hc a b), sub_self]
    · have hm : Multi (rook ι J) Prod.fst f :=
        ⟨fun a b hab => rook_adj.mpr ⟨hab, Or.inr (hc a b)⟩, hr⟩
      rw [ite_eq_left hm, ite_eq_left hc,
        ite_eq_right fun h : ∀ a b, f a = f b => hr fun a b => congrArg Prod.fst (h a b), sub_zero]
  · have hm : ¬Multi (rook ι J) Prod.fst f := by
      rintro ⟨h, hr⟩
      rcases same_row_or_col (A := Set.range f) (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
        exact h a b hab) with h3 | h3
      · exact hr fun a b => h3 _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      · exact hc fun a b => h3 _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [ite_eq_right hm, ite_eq_right hc,
      ite_eq_right fun h : ∀ a b, f a = f b => hc fun a b => congrArg Prod.snd (h a b), sub_zero]

/-- The Bethe entropy of a matrix. -/
theorem rook_bethe (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1)
    (col : ∀ j, ∑ i, p i j ≤ 1) :
    ∑ v : ι × J, negMulLog (p v.1 v.2) - bethe (rook ι J) (fun v => p v.1 v.2) = loss p := by
  have h1 := hasSum_bethe (K := rook ι J) (row := Prod.fst) (x := fun v => p v.1 v.2)
    (fun u v huv h => rook_adj.mpr ⟨huv, Or.inl h⟩) (fun i => by rw [sum_row]; exact row i)
    (rook_poly hp row col)
  have one : ∀ i j, p i j ≤ 1 := fun i j =>
    (single_le_sum (f := fun i => p i j) (fun i _ => hp i j) (mem_univ i)).trans (col j)
  have h2 : HasSum (fun k => ∑ j, (coeff k * (∑ i, p i j) ^ (k + 2) -
      ∑ i, coeff k * p i j ^ (k + 2))) (loss p) :=
    hasSum_sum fun j _ => (hasSum_negMulLog (sum_nonneg fun i _ => hp i j) (col j)).sub
      (hasSum_sum fun i _ => hasSum_negMulLog (hp i j) (one i j))
  refine h1.unique ?_
  convert h2 using 2 with k
  rw [rook_tuples (by omega), mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_sub, mul_sum]

theorem sum_fullSets_rook (y : ι × J → ℝ) :
    ∑ T ∈ fullSets (rook ι J) Prod.fst, ∏ v ∈ T, y v = total fun i j => y (i, j) := by
  symm
  have inj : ∀ f : ι → J, Function.Injective fun i => (i, f i) := fun f i j h =>
    congrArg Prod.fst h
  refine sum_bij (fun f _ => univ.image fun i => (i, f i)) (fun f hf => ?_) (fun f _ g _ h => ?_)
    (fun T hT => ?_) fun f _ => ?_
  · rw [mem_filter] at hf
    refine mem_filter.mpr ⟨mem_univ _, fun u hu v hv h => ?_,
      fun i => ⟨(i, f i), mem_image_of_mem _ (mem_univ i), rfl⟩⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    obtain ⟨hne, h | h⟩ := rook_adj.mp h
    · exact hne (by rw [show i = j from h])
    · exact hne (by rw [hf.2 h])
  · ext i
    have h2 : (i, f i) ∈ univ.image fun i => (i, g i) :=
      h ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp h2
    obtain ⟨rfl, hj⟩ := Prod.mk.inj hj
    exact hj.symm
  · obtain ⟨hI, hf⟩ := (mem_filter.mp hT).2
    have h2 : ∀ i, ∃ j, (i, j) ∈ T := fun i => by
      obtain ⟨⟨i', j⟩, h, rfl⟩ := hf i
      exact ⟨j, h⟩
    choose f hf using h2
    refine ⟨f, mem_filter.mpr ⟨mem_univ f, fun i j h => ?_⟩, ?_⟩
    · by_contra hne
      exact hI _ (hf i) _ (hf j) (rook_adj.mpr ⟨fun h' => hne (congrArg Prod.fst h'), Or.inr h⟩)
    · ext ⟨i, j⟩
      constructor
      · intro h
        obtain ⟨i', _, h⟩ := mem_image.mp h
        exact h ▸ hf i'
      · intro h
        refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
        by_contra hne
        exact hI _ (hf i) _ h (rook_adj.mpr ⟨hne, Or.inl rfl⟩)
  · rw [prod_image fun i _ j _ h => inj f h]

/-- **The capacity bound.** -/
theorem capacity (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (col : ∀ j, ∑ i, p i j ≤ 1)
    (hw : Adm p w) : exp (-loss p) * geo w p ≤ total w := by
  have hrow : ∀ u v : ι × J, u ≠ v → u.1 = v.1 → (rook ι J).Adj u v :=
    fun u v huv h => rook_adj.mpr ⟨huv, Or.inl h⟩
  have r1 : ∀ i, ∑ v : ι × J with v.1 = i, p v.1 v.2 = 1 := fun i => by
    rw [sum_row]; exact row i
  have hP := rook_poly hp row col
  obtain ⟨μ, hμ⟩ := exists_isMaxLaw rook_perfect hP
  have h1 := bethe_le_entMax rook_perfect hP
  rw [entMax_eq hμ] at h1
  have h2 := rook_bethe hp row col
  have h3 := ent_add_le_log (y := fun v => w v.1 v.2) hrow r1 hμ.1 (fun v => hw.1 _ _)
    fun v h => hw.2 _ _ h
  obtain ⟨T, hT⟩ : ∃ T, μ T ≠ 0 := by
    by_contra h
    push Not at h
    have := hμ.1.sum
    simp [h] at this
  have Z0 := pos_of_law (y := fun v => w v.1 v.2) hrow r1 hμ.1 (fun v => hw.1 _ _)
    (fun v h => hw.2 _ _ h) hT
  rw [sum_fullSets_rook] at h3 Z0
  have pos : ∀ i j, 0 < (w i j / p i j) ^ p i j := fun i j => by
    by_cases h : p i j = 0
    · rw [h, rpow_zero]; exact one_pos
    · exact rpow_pos_of_pos (lt_of_le_of_ne (div_nonneg (hw.1 i j) (hp i j))
        (div_ne_zero (hw.2 i j h) h).symm) _
  have g0 : 0 < geo w p := prod_pos fun i _ => prod_pos fun j _ => pos i j
  have h4 : log (geo w p) =
      ∑ v : ι × J, negMulLog (p v.1 v.2) + ∑ v : ι × J, p v.1 v.2 * log (w v.1 v.2) := by
    rw [geo, log_prod fun i _ => (prod_pos fun j _ => pos i j).ne', ← sum_add_distrib,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [log_prod fun j _ => (pos i j).ne']
    refine sum_congr rfl fun j _ => ?_
    by_cases h : p i j = 0
    · simp [h]
    · rw [log_rpow (lt_of_le_of_ne (div_nonneg (hw.1 i j) (hp i j))
        (div_ne_zero (hw.2 i j h) h).symm), log_div (hw.2 i j h) h]
      unfold negMulLog
      ring
  rw [← exp_log g0, ← exp_add, ← le_log_iff_exp_le Z0]
  linarith

end WeightedClasses
