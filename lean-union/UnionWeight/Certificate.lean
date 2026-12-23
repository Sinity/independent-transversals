module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import UnionWeight.Colours
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificates and disjoint cliques

A certificate writes the probability of no conflict, minus `n! / n ^ n`, as a sum of squares, of
union terms and of densities of patterns. This file defines the terms for a graph on `n` rows of
labels and computes them for `k` disjoint cliques of weight `1 / k` in every row, where the labels
are random colours.

* `Pattern`, `Square`, `UnionTerm`, `PatternTerm`, `Certificate`: the parts of a certificate.
* `Pattern.density_cliques`, `Square.value_cliques`, `UnionTerm.value_cliques`,
  `noConflict_cliques`: the values for `k` cliques.
-/

@[expose] public section

namespace UnionWeight

open Finset

variable {n v : ℕ}

/-! ### The terms -/

/-- `v` labels in given rows, with prescribed conflicts and prescribed pairs without conflict. -/
structure Pattern (n v : ℕ) where
  row : Fin v → Fin n
  conflict : Set (Fin v × Fin v)
  free : Set (Fin v × Fin v)

section

variable {L : Fin n → Type} [∀ i, Fintype (L i)]

/-- The labels `x` have the prescribed conflicts and non-conflicts. -/
def Pattern.Holds (P : Pattern n v) (G : SimpleGraph (Σ i, L i)) (x : Fin v → Σ i, L i) : Prop :=
  ∀ a b, (x a).1 ≠ (x b).1 →
    ((a, b) ∈ P.conflict → G.Adj (x a) (x b)) ∧ ((a, b) ∈ P.free → ¬ G.Adj (x a) (x b))

open scoped Classical in
/-- The expectation of `f` for independent labels from the rows `π (row a)`. -/
noncomputable def expect (w : (Σ i, L i) → ℝ) (π : Equiv.Perm (Fin n)) (row : Fin v → Fin n)
    (f : (Fin v → Σ i, L i) → ℝ) : ℝ :=
  ∑ x : Fin v → Σ i, L i with ∀ a, (x a).1 = π (row a), (∏ a, w (x a)) * f x

/-- The mean value over the orders of the rows. -/
noncomputable def meanOrder (f : Equiv.Perm (Fin n) → ℝ) : ℝ := (∑ π, f π) / n.factorial

open scoped Classical in
/-- The probability that random labels from the rows of a pattern have the prescribed conflicts. -/
noncomputable def Pattern.density (P : Pattern n v) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  meanOrder fun π ↦ expect w π P.row fun x ↦ if P.Holds G x then 1 else 0

/-- A quadratic form in the conditional probabilities of patterns that contain the root. -/
structure Square (n : ℕ) where
  size : ℕ
  root : Pattern n size
  size_lt : size < n
  dim : ℕ
  extra : Fin dim → ℕ
  pattern : ∀ i, Pattern n (size + extra i)
  row_eq : ∀ i a, (pattern i).row (Fin.castAdd (extra i) a) = root.row a
  matrix : Fin dim → Fin dim → ℝ
  nonneg : ∀ z : Fin dim → ℝ, 0 ≤ ∑ i, ∑ j, z i * matrix i j * z j

open scoped Classical in
/-- The conditional probability of the pattern `i`, given the labels `x` of the root. -/
noncomputable def Square.prob (S : Square n) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i))
    (π : Equiv.Perm (Fin n)) (x : Fin S.size → Σ i, L i) (i : Fin S.dim) : ℝ :=
  expect w π (fun b ↦ (S.pattern i).row (Fin.natAdd S.size b)) fun y ↦
    if (S.pattern i).Holds G (Fin.append x y) then 1 else 0

open scoped Classical in
/-- The expectation of the quadratic form, if the root pattern holds. -/
noncomputable def Square.value (S : Square n) (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)) :
    ℝ :=
  meanOrder fun π ↦ expect w π S.root.row fun x ↦
    if S.root.Holds G x then ∑ i, ∑ j, S.prob w G π x i * S.matrix i j * S.prob w G π x j else 0

/-- A pattern with two labels `x` and `y` in conflict, and a coefficient. -/
structure UnionTerm (n : ℕ) where
  coeff : ℝ
  size : ℕ
  pattern : Pattern n size
  x : Fin size
  y : Fin size
  row_ne : pattern.row x ≠ pattern.row y
  mem : (x, y) ∈ pattern.conflict

open scoped Classical in
/-- The expectation of `1 - m(N(x) ∪ N(y))`, if the pattern holds, times the coefficient. -/
noncomputable def UnionTerm.value (T : UnionTerm n) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  T.coeff * meanOrder fun π ↦ expect w π T.pattern.row fun x ↦
    if T.pattern.Holds G x then
      1 - ∑ z with (z.1 ≠ (x T.x).1 ∧ G.Adj (x T.x) z) ∨ (z.1 ≠ (x T.y).1 ∧ G.Adj (x T.y) z), w z
    else 0

/-- A pattern of at most `n + 1` labels, with a coefficient that is not negative. -/
structure PatternTerm (n : ℕ) where
  coeff : ℝ
  coeff_nonneg : 0 ≤ coeff
  size : ℕ
  size_le : size ≤ n + 1
  pattern : Pattern n size

/-- The three kinds of terms. -/
structure Certificate (n : ℕ) where
  squares : ℕ
  square : Fin squares → Square n
  unions : ℕ
  union : Fin unions → UnionTerm n
  patterns : ℕ
  pattern : Fin patterns → PatternTerm n

/-- The sum of all terms. -/
noncomputable def Certificate.value (C : Certificate n) (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ s, (C.square s).value w G + ∑ i, (C.union i).value w G +
    ∑ j, (C.pattern j).coeff * (C.pattern j).pattern.density w G

open scoped Classical in
/-- The probability that independent labels from the rows have no conflict. -/
noncomputable def noConflict (w : (Σ i, L i) → ℝ) (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩

end

/-- `k` disjoint cliques, each with one label in every row. -/
def cliques (n k : ℕ) : SimpleGraph (Σ _ : Fin n, Fin k) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 = v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The weight `1 / k` for every label. -/
noncomputable def uniform (n k : ℕ) : (Σ _ : Fin n, Fin k) → ℝ := fun _ ↦ 1 / k

/-! ### Labels as colours -/

/-- The colours fit the pattern: labels in different rows are in conflict if they have the same
colour. -/
def Pattern.Fits (P : Pattern n v) (c : Fin v → ℕ) : Prop :=
  ∀ a b, P.row a ≠ P.row b → ((a, b) ∈ P.conflict → c a = c b) ∧ ((a, b) ∈ P.free → c a ≠ c b)

open scoped Classical in
/-- The indicator of `Pattern.Fits`. -/
noncomputable def Pattern.indicator (P : Pattern n v) (c : Fin v → ℕ) : ℝ :=
  if P.Fits c then 1 else 0

lemma Pattern.fits_comp (P : Pattern n v) (σ : Equiv.Perm ℕ) (c : Fin v → ℕ) :
    P.Fits (σ ∘ c) ↔ P.Fits c := by
  simp [Fits, σ.injective.eq_iff]

lemma Pattern.indicator_invariant (P : Pattern n v) : Invariant P.indicator :=
  fun σ c ↦ by classical exact if_congr (P.fits_comp σ c) rfl rfl

lemma Pattern.indicator_nonneg (P : Pattern n v) (c : Fin v → ℕ) : 0 ≤ P.indicator c := by
  unfold indicator
  split_ifs <;> norm_num

variable {k : ℕ}

lemma meanOrder_const (a : ℝ) : meanOrder (fun _ : Equiv.Perm (Fin n) ↦ a) = a := by
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [meanOrder, Fintype.card_perm, this]

lemma expect_eq_average {π : Equiv.Perm (Fin n)} {row : Fin v → Fin n}
    {f : (Fin v → Σ _ : Fin n, Fin k) → ℝ} {F : (Fin v → ℕ) → ℝ}
    (h : ∀ c : Fin v → Fin k, f (fun a ↦ ⟨π (row a), c a⟩) = F fun a ↦ c a) :
    expect (uniform n k) π row f = average k v F := by
  classical
  simp only [expect, uniform, prod_const, card_univ, Fintype.card_fin, ← mul_sum, average]
  congr 1
  have back {x : Fin v → Σ _ : Fin n, Fin k} (hx : ∀ a, (x a).1 = π (row a)) :
      (fun a ↦ (⟨π (row a), (x a).2⟩ : Σ _ : Fin n, Fin k)) = x :=
    funext fun a ↦ Sigma.ext (hx a).symm HEq.rfl
  refine sum_nbij' (fun x a ↦ (x a).2) (fun c a ↦ ⟨π (row a), c a⟩) (fun _ _ ↦ mem_univ _)
    (fun c _ ↦ by simp) (fun x hx ↦ back (mem_filter.mp hx).2) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  rw [← h, back (mem_filter.mp hx).2]

lemma Pattern.holds_cliques (P : Pattern n v) (π : Equiv.Perm (Fin n)) (c : Fin v → Fin k) :
    P.Holds (cliques n k) (fun a ↦ ⟨π (P.row a), c a⟩) ↔ P.Fits fun a ↦ c a := by
  refine forall₂_congr fun a b ↦ ?_
  by_cases h : P.row a = P.row b
  · simp [h]
  · simp [cliques, h, π.injective.eq_iff, Fin.val_inj]

theorem Pattern.density_cliques (P : Pattern n v) :
    P.density (uniform n k) (cliques n k) = average k v P.indicator := by
  classical
  refine Eq.trans (congrArg meanOrder (funext fun π ↦ ?_)) (meanOrder_const _)
  exact expect_eq_average fun c ↦ if_congr (P.holds_cliques π c) rfl rfl

/-- The square for colours, with a real parameter. -/
noncomputable def Square.form (S : Square n) (t : ℝ) (c : Fin S.size → ℕ) : ℝ :=
  S.root.indicator c * ∑ i, ∑ j, extend t (S.extra i) (S.pattern i).indicator c * S.matrix i j *
    extend t (S.extra j) (S.pattern j).indicator c

lemma Square.prob_cliques (S : Square n) (hk : 0 < k) (π : Equiv.Perm (Fin n))
    (c : Fin S.size → Fin k) (i : Fin S.dim) :
    S.prob (uniform n k) (cliques n k) π (fun a ↦ ⟨π (S.root.row a), c a⟩) i =
      extend (1 / k) (S.extra i) (S.pattern i).indicator fun a ↦ c a := by
  classical
  rw [extend_eq_average hk (S.pattern i).indicator_invariant fun a ↦ (c a).2]
  refine expect_eq_average fun d ↦ ?_
  have h1 : Fin.append (fun a ↦ (⟨π (S.root.row a), c a⟩ : Σ _ : Fin n, Fin k))
      (fun b ↦ ⟨π ((S.pattern i).row (Fin.natAdd S.size b)), d b⟩) =
      fun a ↦ ⟨π ((S.pattern i).row a), Fin.append c d a⟩ := by
    refine funext (Fin.addCases (fun a ↦ ?_) fun b ↦ ?_)
    · rw [Fin.append_left, Fin.append_left, S.row_eq]
    · rw [Fin.append_right, Fin.append_right]
  have h2 : (fun a ↦ ((Fin.append c d a : Fin k) : ℕ)) =
      Fin.append (fun a ↦ (c a : ℕ)) fun b ↦ d b := by
    refine funext (Fin.addCases (fun a ↦ ?_) fun b ↦ ?_)
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [h1, ← h2]
  exact if_congr ((S.pattern i).holds_cliques π _) rfl rfl

theorem Square.value_cliques (S : Square n) (hk : 0 < k) :
    S.value (uniform n k) (cliques n k) = average k S.size (S.form (1 / k)) := by
  classical
  refine Eq.trans (congrArg meanOrder (funext fun π ↦ ?_)) (meanOrder_const _)
  refine expect_eq_average fun c ↦ ?_
  simp only [S.prob_cliques hk, S.root.holds_cliques, form, Pattern.indicator, ite_mul, one_mul,
    zero_mul]

/-- Two labels in conflict have the whole clique as the union of their neighbourhoods. -/
theorem UnionTerm.value_cliques (T : UnionTerm n) :
    T.value (uniform n k) (cliques n k) =
      T.coeff * ((1 - n * (1 / k)) * average k T.size T.pattern.indicator) := by
  classical
  refine congrArg (T.coeff * ·) (Eq.trans (congrArg meanOrder (funext fun π ↦ ?_))
    (meanOrder_const _))
  have scale : (1 - n * (1 / k : ℝ)) * average k T.size T.pattern.indicator =
      average k T.size fun c ↦ (1 - n * (1 / k : ℝ)) * T.pattern.indicator c := by
    rw [average, average, ← mul_sum]
    ring
  rw [scale]
  refine expect_eq_average fun c ↦ ?_
  rw [Pattern.indicator, mul_ite, mul_one, mul_zero]
  by_cases h : T.pattern.Fits fun a ↦ c a
  · rw [ite_eq_left ((T.pattern.holds_cliques π c).mpr h), ite_eq_left h]
    have same : c T.x = c T.y := Fin.ext ((h _ _ T.row_ne).1 T.mem)
    have row : π (T.pattern.row T.x) ≠ π (T.pattern.row T.y) := π.injective.ne T.row_ne
    have near (z : Σ _ : Fin n, Fin k) :
        ((z.1 ≠ π (T.pattern.row T.x) ∧
          (cliques n k).Adj ⟨π (T.pattern.row T.x), c T.x⟩ z) ∨
        (z.1 ≠ π (T.pattern.row T.y) ∧
          (cliques n k).Adj ⟨π (T.pattern.row T.y), c T.y⟩ z)) ↔ c T.x = z.2 := by
      simp only [cliques, ← same]
      constructor
      · rintro (h | h) <;> exact h.2.2
      · intro h
        by_cases hz : z.1 = π (T.pattern.row T.x)
        · exact Or.inr ⟨hz ▸ row, hz ▸ row.symm, h⟩
        · exact Or.inl ⟨hz, Ne.symm hz, h⟩
    congr 1
    rw [sum_filter, sum_congr rfl fun z _ ↦ if_congr (near z) rfl rfl, Fintype.sum_sigma]
    simp [uniform]
  · rw [ite_eq_right fun h' ↦ h ((T.pattern.holds_cliques π c).mp h'), ite_eq_right h]

lemma prod_eq_descFactorial (hk : 0 < k) :
    ∏ j ∈ range n, (1 - j * (1 / k : ℝ)) = k.descFactorial n / k ^ n := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range,
    show (k : ℝ) ^ n = ∏ _j ∈ range n, (k : ℝ) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  field_simp

theorem noConflict_cliques (hk : 0 < k) :
    noConflict (uniform n k) (cliques n k) = ∏ j ∈ range n, (1 - j * (1 / k : ℝ)) := by
  classical
  have inj (x : Fin n → Fin k) : (∀ i j, i ≠ j → ¬ (cliques n k).Adj ⟨i, x i⟩ ⟨j, x j⟩) ↔
      Function.Injective x := by
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij h' ↦ hij (h h'.2)⟩
    by_contra hne
    exact h i j hne ⟨hne, hij⟩
  have card : #{x : Fin n → Fin k | Function.Injective x} = k.descFactorial n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [noConflict, uniform, prod_const, card_univ, Fintype.card_fin]
  rw [filter_congr fun x _ ↦ inj x, sum_const, card, nsmul_eq_mul, prod_eq_descFactorial hk,
    one_div, inv_pow, div_eq_mul_inv]

end UnionWeight
