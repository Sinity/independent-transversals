import FourRows.Checker
import FourRows.Sample

/-!
# Soundness of the checker

* `Certificate.mean_eval_poly`: if the collected coefficients agree, the polynomial has mean zero.
* `Certificate.le_mean`: the resulting lower bound for the probability of no conflict.
* `Certificate.mean_block_eq_zero`: in the case of equality every quadratic form vanishes.
-/

open Finset

namespace FourRows

variable {V : Type*} [Fintype V] (G : ConflictGraph V)

/-! ### Values of polynomials -/

/-- The place number `p`. -/
def place (p : ℕ) : Place := (Fin.ofNat 3 (p / 8), Fin.ofNat 4 (p / 2), Fin.ofNat 2 p)

/-- The number of a place. -/
def placeNum (a : Place) : ℕ := 8 * a.1 + 2 * a.2.1 + a.2.2

lemma placeNum_lt : ∀ a, placeNum a < 24 := by decide

lemma place_placeNum : ∀ a, place (placeNum a) = a := by decide

lemma placeNum_place : ∀ p < 24, placeNum (place p) = p := by decide

/-- The product of `c` over the pairs. -/
noncomputable def pairProd (L : List Pair) (y : Place → V) : ℝ :=
  (L.map fun e ↦ G.c (y (place e.1)) (y (place e.2))).prod

/-- The value of a polynomial for the draw `y`. -/
noncomputable def eval (p : Poly) (y : Place → V) : ℝ :=
  (p.map fun t ↦ (t.1 : ℝ) * pairProd G t.2 y).sum

namespace Poly

variable (y : Place → V)

lemma eval_append (p q : Poly) : eval G (p ++ q) y = eval G p y + eval G q y := by
  simp [eval]

lemma eval_smul (k : ℤ) (p : Poly) : eval G (smul k p) y = k * eval G p y := by
  induction p with
  | nil => simp [eval, smul]
  | cons t p ih =>
    simp only [eval, smul, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma eval_mul (p q : Poly) : eval G (mul p q) y = eval G p y * eval G q y := by
  have step (s : ℤ × List Pair) : eval G (q.map fun t ↦ (s.1 * t.1, s.2 ++ t.2)) y =
      s.1 * pairProd G s.2 y * eval G q y := by
    induction q with
    | nil => simp [eval]
    | cons t q ih =>
      simp only [eval, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
      rw [ih]
      simp only [pairProd, List.map_append, List.prod_append]
      ring
  induction p with
  | nil => simp [eval, mul]
  | cons s p ih =>
    have : mul (s :: p) q = (q.map fun t ↦ (s.1 * t.1, s.2 ++ t.2)) ++ mul p q := rfl
    rw [this, eval_append, ih, step]
    simp only [eval, List.map_cons, List.sum_cons]
    ring

lemma eval_pattern (base avoid : List Pair) : eval G (pattern base avoid) y =
    pairProd G base y *
      (avoid.map fun e ↦ 1 - G.c (y (place e.1)) (y (place e.2))).prod := by
  have : eval G ((avoid.map free).foldr mul [(1, [])]) y =
      (avoid.map fun e ↦ 1 - G.c (y (place e.1)) (y (place e.2))).prod := by
    induction avoid with
    | nil => simp [eval, pairProd]
    | cons e l ih =>
      rw [List.map_cons, List.foldr_cons, eval_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      simp [eval, free, pairProd]
      ring
  rw [pattern, eval_mul, this]
  simp [eval]

lemma eval_pattern_nonneg (base avoid : List Pair) : 0 ≤ eval G (pattern base avoid) y := by
  rw [eval_pattern]
  refine mul_nonneg (List.prod_nonneg fun a ha ↦ ?_) (List.prod_nonneg fun a ha ↦ ?_)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact G.c_nonneg _ _
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact sub_nonneg.mpr (G.c_le_one _ _)

lemma eval_sumTo (f : ℕ → Poly) (k : ℕ) :
    eval G (sumTo k f) y = ∑ i ∈ range k, eval G (f i) y := by
  induction k with
  | zero => simp [eval, sumTo]
  | succ k ih => rw [sumTo, eval_append, ih, sum_range_succ]

lemma below_iff {b : ℕ} {p : Poly} :
    below b p = true ↔ ∀ t ∈ p, ∀ e ∈ t.2, e.1 < b ∧ e.2 < b := by
  simp only [below, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq]

variable {G y} in
/-- The value depends only on the places that occur. -/
lemma eval_congr {b : ℕ} {p : Poly} (hp : below b p = true) {y' : Place → V}
    (h : ∀ a < b, y (place a) = y' (place a)) : eval G p y = eval G p y' := by
  rw [below_iff] at hp
  unfold eval pairProd
  refine congrArg _ (List.map_congr_left fun t ht ↦ congrArg _ (congrArg _
    (List.map_congr_left fun e he ↦ ?_)))
  rw [h _ (hp t ht e he).1, h _ (hp t ht e he).2]

lemma place_up : ∀ p < 16, place (up p) = ConflictGraph.swapParts (place p) := by decide

lemma eval_shift {p : Poly} (hp : below 16 p = true) :
    eval G (shift p) y = eval G p (y ∘ ConflictGraph.swapParts) := by
  rw [below_iff] at hp
  unfold eval pairProd shift
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun t ht ↦ congrArg _ (congrArg _ ?_))
  rw [List.map_map]
  refine List.map_congr_left fun e he ↦ ?_
  simp only [Function.comp_apply, place_up _ (hp t ht e he).1, place_up _ (hp t ht e he).2]

end Poly

/-! ### The nonnegative terms -/

lemma allBelow_iff {k : ℕ} {f : ℕ → Bool} : allBelow k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih => rw [allBelow, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

lemma sumInt_eq (f : ℕ → ℤ) (k : ℕ) : sumInt k f = ∑ i ∈ range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumInt, ih, sum_range_succ]

lemma sq_sum_range (x : ℕ → ℝ) (n : ℕ) : (∑ i ∈ range n, x i) ^ 2 =
    ∑ i ∈ range n, ∑ j ∈ range (i + 1), (if j = i then 1 else 2) * (x i * x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ∑ j ∈ range n, (if j = n then 1 else 2) * (x n * x j) =
        2 * x n * ∑ j ∈ range n, x j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (mem_range.mp hj).ne]
      ring
    rw [sum_range_succ, sum_range_succ, sum_range_succ _ n, this, ← ih, ite_eq_left rfl]
    ring

namespace Block

variable {b : Block}

/-- The mean of a block as a quadratic form in expectations. -/
lemma mean_eq (h : b.valid = true) : G.mean (eval G b.poly) =
    ∑ π, ∑ a, G.partProb π a * (eval G (Poly.pattern b.base b.avoid) (join a a a) *
      ∑ i ∈ range b.funs.length, ∑ j ∈ range (i + 1), (entry b.form i j : ℝ) *
        (G.partMean π a (eval G (b.fn i)) * G.partMean π a (eval G (b.fn j)))) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hroot, hfuns, -⟩ := h
  have hfn (i : ℕ) : Poly.below 16 (b.fn i) = true := by
    unfold fn
    rw [List.getD_eq_getElem?_getD]
    cases hi : b.funs[i]? with
    | none => rfl
    | some p => exact hfuns p (List.mem_of_getElem? hi)
  have congr_root (a b' c : Part → V) :
      ∀ p < 8, join a b' c (place p) = join a a a (place p) := by
    intro p hp
    have : (place p).1 = 0 := by revert p; decide
    simp [join, this]
  have congr_fn (a b' c : Part → V) :
      ∀ p < 16, join a b' c (place p) = join a b' b' (place p) := by
    intro p hp
    have : (place p).1 = 0 ∨ (place p).1 = 1 := by revert p; decide
    rcases this with h | h <;> simp [join, h]
  rw [← G.mean_square (fun i j ↦ (entry b.form i j : ℝ))
    (fun a b' c ↦ Poly.eval_congr hroot (congr_root a b' c))
    (fun i a b' c ↦ Poly.eval_congr (hfn i) (congr_fn a b' c))]
  refine congrArg _ (funext fun y ↦ ?_)
  simp only [poly, Poly.eval_mul, Poly.eval_sumTo, Poly.eval_smul, Poly.eval_shift G y (hfn _)]

/-- The form is a sum of squares. -/
lemma form_nonneg (h : b.valid = true) (A : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range b.funs.length, ∑ j ∈ range (i + 1),
      (entry b.form i j : ℝ) * (A i * A j) := by
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, allBelow_iff, decide_eq_true_eq] at h
  obtain ⟨hden, -, -, hform⟩ := h
  refine nonneg_of_mul_nonneg_right (a := (b.den : ℝ)) ?_ (by exact_mod_cast hden)
  have : (b.den : ℝ) * ∑ i ∈ range b.funs.length, ∑ j ∈ range (i + 1),
      (entry b.form i j : ℝ) * (A i * A j) =
      ∑ k ∈ range b.funs.length, ((b.weights.getD k 0 : ℕ) : ℝ) *
        (∑ i ∈ range b.funs.length, entry b.factors i k * A i) ^ 2 := by
    simp only [sq_sum_range, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have := hform i (mem_range.mp hi) j (mem_range.mp hj)
    rw [sumInt_eq] at this
    have := congrArg (Int.cast : ℤ → ℝ) this
    have e : ((bif Nat.beq j i then 1 else 2 : ℤ) : ℝ) = if j = i then 1 else 2 := by
      by_cases hji : j = i
      · simp [hji]
      · have : Nat.beq j i = false := by rwa [← Bool.not_eq_true, Nat.beq_eq]
        simp [this, hji]
    push_cast [e] at this
    rw [← mul_assoc, this, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [this]
  positivity

lemma mean_nonneg (h : b.valid = true) : 0 ≤ G.mean (eval G b.poly) := by
  rw [mean_eq G h]
  exact sum_nonneg fun π _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (G.partProb_nonneg π a)
    (mul_nonneg (Poly.eval_pattern_nonneg G _ _ _) (form_nonneg h _))

end Block

lemma mean_slackPoly_nonneg : 0 ≤ G.mean (eval G slackPoly) := by
  refine G.mean_slack_nonneg.trans_eq (congrArg _ (funext fun y ↦ ?_))
  have e0 : place 0 = (0, 0, 0) := rfl
  have e1 : place 1 = (0, 0, 1) := rfl
  have e2 : place 2 = (0, 1, 0) := rfl
  have e8 : place 8 = (1, 0, 0) := rfl
  have e10 : place 10 = (1, 1, 0) := rfl
  have e12 : place 12 = (1, 2, 0) := rfl
  have e14 : place 14 = (1, 3, 0) := rfl
  rw [slackPoly, Poly.eval_mul]
  simp only [eval, pairProd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, e0, e1, e2, e8, e10, e12, e14]
  push_cast
  ring

/-! ### Comparison of coefficients -/

open scoped Classical in
/-- The product of `c` over a set of pairs. -/
noncomputable def maskValue (M : ℕ) (y : Place → V) : ℝ :=
  if ∀ i, M.testBit i = true → G.c (y (place (i / 24))) (y (place (i % 24))) = 1 then 1 else 0

lemma c_code {p q : ℕ} (hp : p < 24) (hq : q < 24) (y : Place → V) :
    G.c (y (place (code p q / 24))) (y (place (code p q % 24))) =
      G.c (y (place p)) (y (place q)) := by
  have : code p q = bif Nat.ble p q then 24 * p + q else 24 * q + p := rfl
  rw [this]
  cases Nat.ble p q
  · rw [Bool.cond_false, show (24 * q + p) / 24 = q by omega, show (24 * q + p) % 24 = p by omega]
    exact G.c_symm _ _
  · rw [Bool.cond_true, show (24 * p + q) / 24 = p by omega, show (24 * p + q) % 24 = q by omega]

lemma maskValue_lor (M i : ℕ) (y : Place → V) : maskValue G (M ||| 1 <<< i) y =
    G.c (y (place (i / 24))) (y (place (i % 24))) * maskValue G M y := by
  let P (j : ℕ) : Prop := G.c (y (place (j / 24))) (y (place (j % 24))) = 1
  have : (∀ j, (M ||| 1 <<< i).testBit j = true → P j) ↔
      P i ∧ ∀ j, M.testBit j = true → P j := by
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h i (.inr rfl), fun j hj ↦ h j (.inl hj)⟩,
      fun h j hj ↦ hj.elim (h.2 j) fun e ↦ e ▸ h.1⟩
  unfold maskValue
  split_ifs with h1 h2 h2
  · rw [show G.c (y (place (i / 24))) (y (place (i % 24))) = 1 from (this.mp h1).1, one_mul]
  · exact absurd (this.mp h1).2 h2
  · have h : G.c (y (place (i / 24))) (y (place (i % 24))) = 0 ∨ P i := G.c_eq _ _
    rw [h.resolve_right fun h ↦ h1 (this.mpr ⟨h, h2⟩), zero_mul]
  · rw [mul_zero]

lemma maskValue_maskOf {x : ℕ} {σ : Equiv.Perm Place}
    (hσ : ∀ p < 24, digit x p < 24 ∧ place (digit x p) = σ (place p))
    {L : List Pair} (hL : ∀ e ∈ L, e.1 < 24 ∧ e.2 < 24) (y : Place → V) :
    maskValue G (maskOf x L) y = pairProd G L (y ∘ σ) := by
  induction L with
  | nil => simp [maskValue, maskOf, pairProd]
  | cons e L ih =>
    obtain ⟨hp, hq⟩ := hL e List.mem_cons_self
    change maskValue G (_ ||| 1 <<< _) y = _
    rw [maskValue_lor, ih fun e h ↦ hL e (.tail _ h), c_code G (hσ _ hp).1 (hσ _ hq).1]
    simp [pairProd, (hσ _ hp).2, (hσ _ hq).2]

/-- If a number in base `B` with small digits of both signs is zero, all digits are zero. -/
lemma digits_eq_zero {B : ℤ} {k : ℕ} {a : ℕ → ℤ} (ha : ∀ i, |a i| < B)
    (h : ∑ i ∈ range k, a i * B ^ i = 0) : ∀ i < k, a i = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hB : 0 < B := (abs_nonneg _).trans_lt (ha 0)
    have e : ∑ i ∈ range k, a (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range k, a (i + 1) * B ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    rw [sum_range_succ', e, pow_zero, mul_one] at h
    have h0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨-∑ i ∈ range k, a (i + 1) * B ^ i, by linarith⟩ (ha 0)
    rw [h0, add_zero] at h
    have := ih (fun i ↦ ha (i + 1)) ((mul_eq_zero.mp h).resolve_left hB.ne')
    rintro (_ | i) hi
    exacts [h0, this i (by omega)]

namespace Certificate

variable {C : Certificate}

/-- The permutation number `j` as a permutation of the places. -/
lemma exists_perm {j : ℕ} (h : C.permValid j = true) :
    ∃ (σ : Equiv.Perm Place) (τ : Equiv.Perm (Fin 4)), (∀ a, (σ a).2.1 = τ a.2.1) ∧
      ∀ p < 24, digit (C.places j) p < 24 ∧ place (digit (C.places j) p) = σ (place p) := by
  simp only [permValid, Bool.and_eq_true, allBelow_iff, Nat.blt_eq, Nat.beq_eq] at h
  let σ (a : Place) : Place := place (digit (C.places j) (placeNum a))
  let τ (r : Fin 4) : Fin 4 := (σ (0, r, 0)).2.1
  have hσ : Function.Injective σ := fun a b hab ↦ by
    have ha := h _ (placeNum_lt a)
    have hb := h _ (placeNum_lt b)
    have e := congrArg placeNum hab
    simp only [σ, placeNum_place _ ha.1, placeNum_place _ hb.1] at e
    have := ha.2.1.symm.trans ((congrArg (digit (C.placesInv j)) e).trans hb.2.1)
    rw [← place_placeNum a, this, place_placeNum]
  have hσ' := Finite.injective_iff_bijective.mp hσ
  have first : ∀ a : Place, 2 * rowOf (placeNum a) = placeNum (0, a.2.1, 0) := by decide
  have hrow (a : Place) : (σ a).2.1 = τ a.2.1 := by
    have h1 := (h _ (placeNum_lt a)).2.2
    change rowOf _ = rowOf (digit _ (2 * rowOf (placeNum a))) at h1
    rw [first a] at h1
    have key : ∀ p : ℕ, ((place p).2.1 : ℕ) = rowOf p := fun p ↦ rfl
    exact Fin.ext ((key _).trans (h1.trans (key _).symm))
  have hτ : Function.Surjective τ := fun r ↦ by
    obtain ⟨a, ha⟩ := hσ'.2 (0, r, 0)
    exact ⟨a.2.1, by rw [← hrow, ha]⟩
  refine ⟨Equiv.ofBijective σ hσ', Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hτ),
    hrow, fun p hp ↦ ⟨(h p hp).1, ?_⟩⟩
  simp only [Equiv.ofBijective_apply, σ, placeNum_place p hp]

/-- The collected coefficients `a` of the representatives. -/
lemma exists_coeff (hC : ∀ j < C.numPerms, C.permValid j = true) (p : Poly) (w : ℕ)
    (hp : p.below 24 = true) (h : C.matched p w = true) :
    ∃ a : ℕ → ℤ, (C.total Int.toNat p w : ℤ) - C.total (fun a ↦ (-a).toNat) p w =
        ∑ i ∈ range C.numReps, a i * (2 ^ C.digitBits) ^ i ∧
      (∀ i, |a i| ≤ p.size) ∧
      G.mean (eval G p) = ∑ i ∈ range C.numReps, a i * G.mean (maskValue G (C.reps i)) := by
  induction p generalizing w with
  | nil => exact ⟨0, by simp [total], by simp [Poly.size], by simp [eval, ConflictGraph.mean]⟩
  | cons t p ih =>
    simp only [matched, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨hi, hj, hm⟩, h⟩ := h
    rw [Poly.below_iff] at hp
    obtain ⟨a, h1, h2, h3⟩ := ih _ (Poly.below_iff.mpr fun t ht ↦ hp t (.tail _ ht)) h
    obtain ⟨σ, τ, hτ, hσ⟩ := exists_perm (hC _ hj)
    have value : G.mean (maskValue G (C.reps (Nat.mod w 256))) = G.mean (pairProd G t.2) := by
      rw [← hm, ← G.mean_comp σ τ hτ (pairProd G t.2)]
      exact congrArg _ (funext fun y ↦ maskValue_maskOf G hσ (hp t List.mem_cons_self) y)
    generalize hw : Nat.mod w 256 = k at *
    have hk : k ∈ range C.numReps := mem_range.mpr hi
    refine ⟨fun i ↦ (if i = k then t.1 else 0) + a i, ?_, fun i ↦ ?_, ?_⟩
    · have total_cons (f : ℤ → ℕ) : (C.total f (t :: p) w : ℤ) =
          f t.1 * (2 ^ C.digitBits) ^ k + C.total f p (Nat.div w 65536) := by
        change ((f t.1 <<< (C.digitBits * Nat.mod w 256) + C.total f p _ : ℕ) : ℤ) = _
        rw [hw, Nat.shiftLeft_eq, pow_mul]
        push_cast
        rfl
      have hz : ((t.1.toNat : ℕ) : ℤ) - ((-t.1).toNat : ℕ) = t.1 := Int.toNat_sub_toNat_neg t.1
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hk, ite_true, ← h1]
      rw [total_cons, total_cons]
      linear_combination (2 ^ C.digitBits) ^ k * hz
    · have : ((Poly.size (t :: p) : ℕ) : ℤ) = |t.1| + Poly.size p := by
        change ((t.1.natAbs + Poly.size p : ℕ) : ℤ) = _
        push_cast
        rfl
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h2 i))
      split_ifs <;> simp
    · simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, add_mul, sum_add_distrib, ite_mul,
        zero_mul, sum_ite_eq', hk, ite_true, ← h3, value]
      rw [← G.mean_mul_left, ← G.mean_add]
      exact congrArg _ (funext fun y ↦ by simp [eval])

/-- **Soundness of the comparison.** -/
theorem mean_eval_poly (h : C.valid = true) : G.mean (eval G C.poly) = 0 := by
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, allBelow_iff, Nat.beq_eq] at h
  obtain ⟨-, -, hC, ⟨hp, hm⟩, hsize, ht⟩ := h
  obtain ⟨a, h1, h2, h3⟩ := exists_coeff G hC _ _ hp hm
  rw [ht, sub_self] at h1
  have := digits_eq_zero (B := 2 ^ C.digitBits)
    (fun i ↦ (h2 i).trans_lt (by exact_mod_cast hsize)) h1.symm
  rw [h3]
  exact sum_eq_zero fun i hi ↦ by rw [this i (mem_range.mp hi)]; simp

lemma mean_eval_append (p q : Poly) :
    G.mean (eval G (p ++ q)) = G.mean (eval G p) + G.mean (eval G q) := by
  rw [← G.mean_add]
  exact congrArg _ (funext fun y ↦ Poly.eval_append G y p q)

lemma mean_eval_smul (k : ℤ) (p : Poly) :
    G.mean (eval G (p.smul k)) = k * G.mean (eval G p) := by
  rw [← G.mean_mul_left]
  exact congrArg _ (funext fun y ↦ Poly.eval_smul G y k p)

lemma mean_flatMap_nonneg {ι : Type*} {l : List ι} {f : ι → Poly}
    (h : ∀ i ∈ l, 0 ≤ G.mean (eval G (f i))) : 0 ≤ G.mean (eval G (l.flatMap f)) := by
  induction l with
  | nil => simp [eval, ConflictGraph.mean]
  | cons i l ih =>
    rw [List.flatMap_cons, mean_eval_append]
    exact add_nonneg (h i List.mem_cons_self) (ih fun i hi ↦ h i (.tail _ hi))

/-- The mean of the blocks is at most the distance to the bound. -/
lemma mean_blocks_le (h : C.valid = true) : G.mean (eval G (C.blocks.flatMap Block.poly)) ≤
    C.scale * (G.mean (eval G goalPoly) - 3 / 32 * G.mean fun _ ↦ 1) := by
  have zero := mean_eval_poly G h
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hs, hs'⟩, -⟩ := h
  have h2 := mean_flatMap_nonneg G (l := C.densities)
    (f := fun d ↦ Poly.smul (d.coeff : ℤ) (Poly.pattern d.base d.avoid)) fun d _ ↦ by
      rw [mean_eval_smul]
      exact mul_nonneg (by positivity)
        (G.mean_nonneg fun y ↦ Poly.eval_pattern_nonneg G y _ _)
  have h3 : (0 : ℝ) ≤ C.slack * G.mean (eval G slackPoly) :=
    mul_nonneg (by positivity) (mean_slackPoly_nonneg G)
  have const (a : ℕ) : G.mean (eval G [((a : ℤ), [])]) = a * G.mean fun _ ↦ 1 := by
    rw [← G.mean_mul_left]
    exact congrArg _ (funext fun y ↦ by simp [eval, pairProd])
  have e : ((3 * (C.scale / 32) : ℕ) : ℝ) = 3 / 32 * C.scale := by
    have : 32 * (C.scale / 32) = C.scale := by
      have : C.scale % 32 = 0 := hs'
      omega
    have := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at this ⊢
    linarith
  rw [poly, mean_eval_append, mean_eval_append, mean_eval_append, mean_eval_append,
    mean_eval_smul, mean_eval_smul, const, e] at zero
  push_cast at zero
  linarith

lemma block_valid (h : C.valid = true) : ∀ b ∈ C.blocks, b.valid = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2.1

/-- **A valid certificate implies the bound.** -/
theorem le_mean (h : C.valid = true) :
    3 / 32 * G.mean (fun _ ↦ 1) ≤ G.mean (eval G goalPoly) := by
  have h1 := (mean_flatMap_nonneg G fun b hb ↦
    Block.mean_nonneg G (block_valid h b hb)).trans (mean_blocks_le G h)
  simp only [valid, Bool.and_eq_true, Nat.blt_eq] at h
  have hs : (0 : ℝ) < C.scale := by exact_mod_cast h.1.1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hs)

/-- If the bound is attained, all blocks have mean zero. -/
theorem mean_block_eq_zero (h : C.valid = true)
    (eq : G.mean (eval G goalPoly) = 3 / 32 * G.mean fun _ ↦ 1) {b : Block}
    (hb : b ∈ C.blocks) : G.mean (eval G b.poly) = 0 := by
  have h1 := mean_blocks_le G h
  rw [eq, sub_self, mul_zero] at h1
  refine le_antisymm ?_ (Block.mean_nonneg G (block_valid h b hb))
  obtain ⟨l, l', e⟩ := List.append_of_mem hb
  have nonneg := fun k (hk : k ⊆ C.blocks) ↦ mean_flatMap_nonneg G (l := k) (f := Block.poly)
    fun b hb ↦ Block.mean_nonneg G (block_valid h b (hk hb))
  have n1 := nonneg l (by rw [e]; exact List.subset_append_left _ _)
  have n2 := nonneg l' (by
    rw [e]; exact fun x hx ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  rw [e, List.flatMap_append, List.flatMap_cons, mean_eval_append, mean_eval_append] at h1
  linarith

end Certificate

end FourRows
