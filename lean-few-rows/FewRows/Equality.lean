module

public import FewRows.Bound
public import FewRows.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The case of equality

If the bound is attained, every term of the certificate vanishes. The first terms of a certificate
with `HasEqualityTerms` say that every label has conflict mass `1 / 2` and that the patterns
excluded in `ConflictGraph.exists_ring` do not occur. So the conflicts form a ring.

* `IsRing`: the rows lie on a circle, and the half `A i` of every row is joined completely to the
  other half of the next row.
* `eq_two_div_iff_of_hasRing`: equality in the bound for rows with positive weights.
* `eq_two_mul_pow_iff_of_eq_two_div_iff`: equality in the bound for rows of `2 * d` labels.
* `eq_two_div_iff_of_proves` and `eq_two_mul_pow_iff_of_proves`: both for a certificate.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n]

/-- The edges between different rows form a ring: `pos` numbers the rows around a circle, and the
labels in `A i` are joined to the labels outside `A j` in the next row `j`, and to no others. -/
def IsRing {L : Fin n → Type*} (H : SimpleGraph (Σ i, L i)) (A : ∀ i, Set (L i)) : Prop :=
  ∃ pos : Equiv.Perm (Fin n), ∀ i j x y, i ≠ j → (H.Adj ⟨i, x⟩ ⟨j, y⟩ ↔
    (pos j = pos i + 1 ∧ x ∈ A i ∧ y ∉ A j) ∨ (pos i = pos j + 1 ∧ y ∈ A j ∧ x ∉ A i))

/-- The list starts with positive multiples of four terms: the slack of one label; a label in
conflict with two rows; conflicts `x y` and `x' y'` between two rows without the conflict `x y'`;
and, for at least six rows, a conflict between any two of three rows. -/
def HasEqualityTerms (n : ℕ) (l : List Term) : Prop :=
  ∃ m₁ zs w₁ m₂ w₂ m₃ w₃ l', 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧
    l = ⟨false, m₁, [], [], [(0, zs)], w₁⟩ :: ⟨false, m₂, [(0, n), (0, 2 * n)], [], [], w₂⟩ ::
      ⟨false, m₃, [(0, n), (1, n + 1)], [(0, n + 1)], [], w₃⟩ :: l' ∧
    (6 ≤ n → ∃ m₄ w₄ l'', 0 < m₄ ∧
      l' = ⟨false, m₄, [(0, n), (n + 1, 2 * n), (1, 2 * n + 1)], [], [], w₄⟩ :: l'')

namespace ConflictGraph

variable (G : ConflictGraph V (Fin n)) (pos : ∀ v, 0 < G.weight v)

omit [NeZero n] in
include pos in
/-- A nonnegative function with mean zero vanishes at every draw from different rows. -/
lemma apply_eq_zero {P : Type*} [Fintype P] [DecidableEq P] {ρ : P → Fin n}
    {f : Equiv.Perm (Fin n) → (P → V) → ℝ} (hf : ∀ π y, 0 ≤ f π y)
    (h : ∑ π, ∑ y, G.drawProb ρ π y * f π y = 0) (π : Equiv.Perm (Fin n))
    {y : P → V} (hy : ∀ p, G.row (y p) = π (ρ p)) : f π y = 0 := by
  have nonneg π y : 0 ≤ G.drawProb ρ π y * f π y :=
    mul_nonneg (G.drawProb_nonneg _ _ _) (hf _ _)
  have h1 := (sum_eq_zero_iff_of_nonneg fun π _ ↦ sum_nonneg fun y _ ↦ nonneg π y).mp h π
    (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun y _ ↦ nonneg π y).mp h1 y (mem_univ _)
  refine (mul_eq_zero.mp h2).resolve_left (prod_ne_zero_iff.mpr fun p _ ↦ ?_)
  rw [prob, ite_eq_left (hy p)]
  exact (pos _).ne'

omit [NeZero n] in
include pos in
lemma sum_eq_half {x : Fin n × Fin n} {l : List (Fin n × Fin n)}
    (nodup : (l.map Prod.fst).Nodup) (hx : x ∉ l) (h : G.placeMean (G.slackValue (x, l)) = 0)
    (u : V) : ∑ v, G.weight v * G.c u v = 1 / 2 := by
  let s (π : Equiv.Perm (Fin n)) (u : V) : ℝ :=
    (l.map fun z ↦ ∑ v, G.prob (π z.1) v * G.c u v).sum
  have hs π u : s π u ≤ ∑ v, G.weight v * G.c u v := G.sum_map_prob_le Prod.fst π nodup u
  have mean : ∑ π, ∑ y, G.drawProb Prod.fst π y * (1 - 2 * s π (y x)) = 0 := by
    rw [← h]
    refine sum_congr rfl fun π _ ↦ ?_
    simpa only [one_mul] using
      (G.sum_drawProb_mul_slackValue Prod.fst π hx (f := fun _ ↦ 1) fun _ _ _ _ ↦ rfl).symm
  choose d hd using G.exists_row
  let π := Equiv.swap x.1 (G.row u)
  have key := G.apply_eq_zero pos (f := fun π y ↦ 1 - 2 * s π (y x))
    (fun π y ↦ by linarith [hs π (y x), G.sum_c_le (y x)]) mean π
    (y := fun p ↦ if p = x then u else d (π p.1)) fun p ↦ by
      split_ifs with hp
      · rw [hp, Equiv.swap_apply_left]
      · exact hd _
  simp only [ite_true] at key
  linarith [hs π u, G.sum_c_le u]

omit [Fintype V] [NeZero n] in
/-- A permutation that moves the first three rows to three given rows. -/
lemma exists_perm {a₀ a₁ a₂ r₀ r₁ r₂ : Fin n} (h01 : a₁ ≠ a₀) (h02 : a₂ ≠ a₀) (h12 : a₂ ≠ a₁)
    (hxy : r₀ ≠ r₁) (hxz : r₀ ≠ r₂) (hyz : r₁ ≠ r₂) :
    ∃ π : Equiv.Perm (Fin n), π a₀ = r₀ ∧ π a₁ = r₁ ∧ π a₂ = r₂ := by
  let σ := Equiv.swap a₀ (r₀)
  let τ := Equiv.swap (σ a₁) (r₁)
  let υ := Equiv.swap (τ (σ a₂)) (r₂)
  have h0 : σ a₀ = r₀ := Equiv.swap_apply_left _ _
  have h1 : τ (σ a₁) = r₁ := Equiv.swap_apply_left _ _
  have h0' : τ (r₀) = r₀ :=
    Equiv.swap_apply_of_ne_of_ne (h0 ▸ (σ.injective.ne h01).symm) hxy
  refine ⟨(σ.trans τ).trans υ, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change υ (τ (σ a₀)) = _
    rw [h0, h0']
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ h02 ?_) hxz
    exact σ.injective (τ.injective (by rw [← h, h0, h0']))
  · change υ (τ (σ a₁)) = _
    rw [h1]
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ h12 ?_) hyz
    exact σ.injective (τ.injective (by rw [← h, h1]))

/-- A draw with two given labels in each of three given rows. -/
lemma exists_draw (hn : 3 ≤ n) {x x' y y' z z' : V} (hx : G.row x = G.row x')
    (hy : G.row y = G.row y') (hz : G.row z = G.row z') (hxy : G.row x ≠ G.row y)
    (hxz : G.row x ≠ G.row z) (hyz : G.row y ≠ G.row z) :
    ∃ (π : Equiv.Perm (Fin n)) (d : Fin n × Fin n → V), (∀ p, G.row (d p) = π p.1) ∧
      d (place n 0) = x ∧ d (place n 1) = x' ∧ d (place n n) = y ∧ d (place n (n + 1)) = y' ∧
      d (place n (2 * n)) = z ∧ d (place n (2 * n + 1)) = z' := by
  classical
  let a (k : ℕ) (hk : k < 3) : Fin n := ⟨k, by omega⟩
  let a₀ := a 0 (by omega)
  let a₁ := a 1 (by omega)
  let a₂ := a 2 (by omega)
  have h01 : a₁ ≠ a₀ := by simp [a₀, a₁, a, Fin.ext_iff]
  have h02 : a₂ ≠ a₀ := by simp [a₀, a₂, a, Fin.ext_iff]
  have h12 : a₂ ≠ a₁ := by simp [a₁, a₂, a, Fin.ext_iff]
  obtain ⟨π, hπ₀, hπ₁, hπ₂⟩ := exists_perm h01 h02 h12 hxy hxz hyz
  choose d hd using G.exists_row
  have hplace (k : ℕ) (hk : k < 3) (b : ℕ) (hb : b < n) :
      place n (k * n + b) = (a k hk, ⟨b, hb⟩) := by
    have := place_mul_add (a k hk, (⟨b, hb⟩ : Fin n))
    rwa [show n * (a k hk).val = k * n from Nat.mul_comm _ _] at this
  have p0 : place n 0 = (a₀, ⟨0, by omega⟩) := by simpa using hplace 0 (by omega) 0 (by omega)
  have p1 : place n 1 = (a₀, ⟨1, by omega⟩) := by simpa using hplace 0 (by omega) 1 (by omega)
  have p2 : place n n = (a₁, ⟨0, by omega⟩) := by simpa using hplace 1 (by omega) 0 (by omega)
  have p3 : place n (n + 1) = (a₁, ⟨1, by omega⟩) := by
    simpa using hplace 1 (by omega) 1 (by omega)
  have p4 : place n (2 * n) = (a₂, ⟨0, by omega⟩) := by
    simpa using hplace 2 (by omega) 0 (by omega)
  have p5 : place n (2 * n + 1) = (a₂, ⟨1, by omega⟩) := hplace 2 (by omega) 1 (by omega)
  refine ⟨π, fun p ↦ if p.1 = a₀ then (if p.2.val = 0 then x else x') else
    if p.1 = a₁ then (if p.2.val = 0 then y else y') else
    if p.1 = a₂ then (if p.2.val = 0 then z else z') else d (π p.1), fun p ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h h' h h' h h'
    · rw [h, hπ₀]
    · rw [h, hπ₀, hx]
    · rw [h, hπ₁]
    · rw [h, hπ₁, hy]
    · rw [h, hπ₂]
    · rw [h, hπ₂, hz]
    · exact hd _
  · rw [p0, p1, p2, p3, p4, p5]
    simp [h01, h02, h12]

end ConflictGraph

/-- **A certificate implies the case of equality**, for a conflict graph. -/
theorem hasRing_of_proves {C : Certificate} {D g k a s : ℕ} {b : ℕ → ℕ} {l : List Term}
    (h : C.Proves n D g k b a l s) (hl : HasEqualityTerms n l) (hn : 3 ≤ n) (hn' : n ≤ 7)
    (G : ConflictGraph V (Fin n)) (pos : ∀ v, 0 < G.weight v)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (eq : Certificate.goalMean G = 2 / 2 ^ n * G.placeMean fun _ ↦ 1) :
    G.HasRing := by
  obtain ⟨m₁, zs, w₁, m₂, w₂, m₃, w₃, l', hm₁, hm₂, hm₃, rfl, h₄⟩ := hl
  have valid := List.all_eq_true.mp h.terms _ List.mem_cons_self
  have t₁ := h.mean_eq_zero G eq List.mem_cons_self hm₁
  have t₂ := h.mean_eq_zero G eq (.tail _ List.mem_cons_self) hm₂
  have t₃ := h.mean_eq_zero G eq (.tail _ (.tail _ List.mem_cons_self)) hm₃
  have ne {u v : V} (h : G.c u v = 1) : G.row u ≠ G.row v := fun e ↦ by
    rw [loop u v e] at h
    exact zero_ne_one h
  have hc (u v : V) : 0 ≤ G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]
  have hc' (u v : V) : 0 ≤ 1 - G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]
  refine G.exists_ring hn hn' loop (fun u ↦ ?_) (fun u v w h1 h2 ↦ ?_)
    (fun x x' y y' hx hy h1 h2 ↦ ?_) fun h6 x x' y y' z z' hx hy hz h1 h2 h3 ↦ ?_
  · simp only [Certificate.termValid, Bool.and_eq_true] at valid
    obtain ⟨nodup, hx, -⟩ := Certificate.slacksValid_place
      (Certificate.slackPlacesValid_iff.mp valid.2.1) valid.2.2
    refine G.sum_eq_half pos nodup hx (Eq.trans (congrArg G.placeMean (funext fun y ↦ ?_)) t₁) u
    simp [pairProd, Term.factors, Certificate.factorValue, ConflictGraph.slackValue,
      Function.comp_def]
  · by_contra hvw
    obtain ⟨π, d, hd, d0, -, d2, -, d4, -⟩ := G.exists_draw hn (x := u) (y := v) (z := w)
      rfl rfl rfl (ne h1) (ne h2) hvw
    have := G.apply_eq_zero pos (f := fun _ y ↦ G.c (y (place n 0)) (y (place n n)) *
      G.c (y (place n 0)) (y (place n (2 * n)))) (fun _ _ ↦ mul_nonneg (hc _ _) (hc _ _))
      (Eq.trans (congrArg G.placeMean (funext fun y ↦ by
        simp [pairProd, Term.factors, pairValue])) t₂) π hd
    simp only [d0, d2, d4, h1, h2, mul_one, one_ne_zero] at this
  · obtain ⟨z, hz, hz'⟩ := G.exists_row_ne hn (G.row x) (G.row y)
    obtain ⟨π, d, hd, d0, d1, d2, d3, -, -⟩ := G.exists_draw hn hx hy (rfl : G.row z = G.row z)
      (ne h1) hz hz'
    have := G.apply_eq_zero pos (f := fun _ y ↦ G.c (y (place n 0)) (y (place n n)) *
      G.c (y (place n 1)) (y (place n (n + 1))) * (1 - G.c (y (place n 0)) (y (place n (n + 1)))))
      (fun _ _ ↦ mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hc' _ _))
      (Eq.trans (congrArg G.placeMean (funext fun y ↦ by
        simp [pairProd, Term.factors, pairValue,
          Certificate.factorValue])) t₃) π hd
    simp only [d0, d1, d2, d3, h1, h2, one_mul] at this
    linarith
  · obtain ⟨m₄, w₄, l'', hm₄, rfl⟩ := h₄ h6
    have t₄ := h.mean_eq_zero G eq (.tail _ (.tail _ (.tail _ List.mem_cons_self))) hm₄
    obtain ⟨π, d, hd, d0, d1, d2, d3, d4, d5⟩ := G.exists_draw hn hx hy hz (ne h1)
      (hx ▸ hz ▸ ne h3) (hy ▸ ne h2)
    have := G.apply_eq_zero pos (f := fun _ y ↦ G.c (y (place n 0)) (y (place n n)) *
      (G.c (y (place n (n + 1))) (y (place n (2 * n))) *
        G.c (y (place n 1)) (y (place n (2 * n + 1)))))
      (fun _ _ ↦ mul_nonneg (hc _ _) (mul_nonneg (hc _ _) (hc _ _)))
      (Eq.trans (congrArg G.placeMean (funext fun y ↦ by
        simp [pairProd, Term.factors, pairValue])) t₄) π hd
    simp only [d0, d1, d2, d3, d4, d5, h1, h2, h3, mul_one, one_ne_zero] at this

section

variable {L : Fin n → Type*} {H : SimpleGraph (Σ i, L i)} {A : ∀ i, Set (L i)}

/-- In a ring a transversal is independent if it lies in the halves `A i` or outside all of them. -/
lemma IsRing.independent_iff (h : IsRing H A) (x : ∀ i, L i) :
    (∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩) ↔ (∀ i, x i ∈ A i) ∨ ∀ i, x i ∉ A i := by
  obtain ⟨pos, h⟩ := h
  constructor
  · intro hx
    by_contra! hA
    obtain ⟨⟨j, hj⟩, i, hi⟩ := hA
    let P (i : Fin n) : Prop := x i ∈ A i
    let e (k : ℕ) : Fin n := pos.symm (Fin.ofNat n ((pos i).val + k))
    have he {k : ℕ} {r : Fin n} (hk : ((pos i).val + k) % n = (pos r).val) : e k = r := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext hk
    have step (k : ℕ) : P (e k) := by
      induction k with
      | zero =>
        rw [he (r := i) (Nat.mod_eq_of_lt (pos i).2)]
        exact hi
      | succ k ih =>
        by_contra hk
        have ne : e k ≠ e (k + 1) := fun h ↦ hk (h ▸ ih)
        refine hx _ _ ne ((h _ _ _ _ ne).mpr (.inl ⟨?_, ih, hk⟩))
        simp only [e, Equiv.apply_symm_apply]
        ext
        simp [Fin.val_add, ← add_assoc]
    have := step ((pos j).val + n - (pos i).val)
    rw [he (r := j)] at this
    · exact hj this
    · have := (pos i).2
      rw [show (pos i).val + ((pos j).val + n - (pos i).val) = (pos j).val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (pos j).2]
  · rintro hx i j hij hadj
    rcases (h _ _ _ _ hij).mp hadj with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact hx.elim (fun hx ↦ h2 (hx j)) fun hx ↦ hx i h1
    · exact hx.elim (fun hx ↦ h2 (hx i)) fun hx ↦ hx j h1

variable [∀ i, Fintype (L i)]

open scoped Classical in
/-- A ring attains the bound. -/
lemma IsRing.sum_eq (h : IsRing H A) {w : (Σ i, L i) → ℝ} (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (half : ∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n := by
  have half' i : ∑ x with x ∈ (A i)ᶜ, w ⟨i, x⟩ = 1 / 2 := by
    have := sum_filter_add_sum_filter_not univ (· ∈ A i) fun x ↦ w ⟨i, x⟩
    rw [half, total] at this
    have compl : ∑ x with x ∈ (A i)ᶜ, w ⟨i, x⟩ = ∑ x with x ∉ A i, w ⟨i, x⟩ :=
      sum_congr (by ext; simp) fun _ _ ↦ rfl
    rw [compl]
    linarith
  have prod (B : ∀ i, Set (L i)) (hB : ∀ i, ∑ x with x ∈ B i, w ⟨i, x⟩ = 1 / 2) :
      ∑ x : ∀ i, L i with ∀ i, x i ∈ B i, ∏ i, w ⟨i, x i⟩ = 1 / 2 ^ n := by
    have := prod_univ_sum (fun i ↦ ({x | x ∈ B i} : Finset (L i))) fun i x ↦ w ⟨i, x⟩
    simp only [hB, prod_const, card_univ, Fintype.card_fin, one_div, inv_pow] at this
    rw [one_div, this]
    exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  have union : ({x | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩} : Finset (∀ i, L i)) =
      ({x | ∀ i, x i ∈ A i} : Finset _) ∪ ({x | ∀ i, x i ∈ (A i)ᶜ} : Finset _) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, h.independent_iff, Set.mem_compl_iff]
  rw [union, sum_union]
  · calc _ = (1 / 2 ^ n + 1 / 2 ^ n : ℝ) := congrArg₂ (· + ·) (by convert prod A half)
          (by convert prod (fun i ↦ (A i)ᶜ) (fun i ↦ by convert half' i))
      _ = 2 / 2 ^ n := by ring
  · rw [disjoint_filter]
    exact fun x _ h1 h2 ↦ h2 0 (h1 0)

end

open scoped Classical in
/-- **The case of equality** for rows with positive weights: if the conflicts form a ring whenever
the bound is attained, then it is attained exactly by the rings whose halves have weight `1 / 2`. -/
theorem eq_two_div_iff_of_hasRing {L : Fin n → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (hasRing : ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
      ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n → (ofSimpleGraph nonneg total H conflicts).HasRing) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A := by
  refine ⟨fun eq ↦ ?_, fun ⟨A, half, ring⟩ ↦ ring.sum_eq total half⟩
  obtain ⟨σ, A, half, hA⟩ := hasRing eq
  refine ⟨fun i ↦ {x | ⟨i, x⟩ ∈ A}, fun i ↦ ?_, σ, fun i j x y hij ↦ ?_⟩
  · rw [← half i, Fintype.sum_sigma, Fintype.sum_eq_single i, sum_filter]
    · exact sum_congr rfl fun x _ ↦ if_congr (by simp [ofSimpleGraph]) rfl rfl
    · exact fun j hj ↦ sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hj h.1
  · have : (ofSimpleGraph nonneg total H conflicts).c ⟨i, x⟩ ⟨j, y⟩ = 1 ↔ H.Adj ⟨i, x⟩ ⟨j, y⟩ := by
      simp [ofSimpleGraph, hij.symm]
    rw [← this, hA]
    rfl

open scoped Classical in
/-- **A certificate implies the case of equality**, for rows with positive weights. -/
theorem eq_two_div_iff_of_proves {C : Certificate} {D g k a s : ℕ} {b : ℕ → ℕ} {l : List Term}
    (h : C.Proves n D g k b a l s) (hl : HasEqualityTerms n l) (hn : 3 ≤ n) (hn' : n ≤ 7)
    {L : Fin n → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ) (pos : ∀ v, 0 < w v)
    (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A :=
  eq_two_div_iff_of_hasRing (fun v ↦ (pos v).le) total H conflicts fun eq ↦
    hasRing_of_proves h hl hn hn' _ pos (fun u v e ↦ ite_eq_right fun h ↦ h.1 e.symm)
      (by rw [goalMean_ofSimpleGraph, placeMean_one, eq, mul_comm])

open scoped Classical in
/-- **The case of equality** for rows of `2 * d` labels from the case of positive weights: the bound
is attained exactly by the rings whose halves have `d` labels. -/
theorem eq_two_mul_pow_iff_of_eq_two_div_iff {L : Fin n → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (H : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d)
    (weights : ∀ [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ), (∀ v, 0 < w v) →
      (∀ i, ∑ x, w ⟨i, x⟩ = 1) → (∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) →
      (∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
        ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A)) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ n ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing H A := by
  have (r : Fin n) : Finite (L r) := Nat.finite_of_card_ne_zero (by rw [size]; omega)
  have (r : Fin n) : Fintype (L r) := Fintype.ofFinite _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key := weights (fun _ : Σ r, L r ↦ 1 / (2 * d : ℝ))
    (fun _ ↦ by positivity) (sum_uniform hd size) (conflicts_uniform hd H degree)
  rw [sum_prod_uniform, div_eq_div_iff (by positivity) (by positivity), mul_pow] at key
  have left (N : ℕ) : (N : ℝ) * 2 ^ n = 2 * (2 ^ n * d ^ n) ↔ N = 2 * d ^ n := by
    rw [show (2 : ℝ) * (2 ^ n * d ^ n) = 2 * d ^ n * 2 ^ n by ring,
      mul_left_inj' (by positivity)]
    exact_mod_cast Iff.rfl
  rw [← left, key]
  refine exists_congr fun A ↦ and_congr_left' (forall_congr' fun r ↦ ?_)
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_eq_div_iff (by positivity) two_ne_zero, one_mul,
    mul_comm, mul_right_inj' two_ne_zero, Nat.cast_inj, Set.ncard_eq_toFinset_card']
  simp [Set.toFinset]

/-- **A certificate implies the case of equality**, for rows of `2 * d` labels. -/
theorem eq_two_mul_pow_iff_of_proves {C : Certificate} {D g k a s : ℕ} {b : ℕ → ℕ}
    {l : List Term} (h : C.Proves n D g k b a l s) (hl : HasEqualityTerms n l) (hn : 3 ≤ n)
    (hn' : n ≤ 7) {L : Fin n → Type*} {d : ℕ} (hd : 0 < d) (size : ∀ r, Nat.card (L r) = 2 * d)
    (H : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ n ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing H A :=
  eq_two_mul_pow_iff_of_eq_two_div_iff hd size H degree fun w pos total conflicts ↦
    eq_two_div_iff_of_proves h hl hn hn' w pos total H conflicts

end FewRows
