module

public import Rows.Checker
public import Rows.Sample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker

* `Block.total_nonneg`: the terms of a quadratic form have a nonnegative mean.
* `Frame.collected`, `Collected.append`: the meaning of a checked part, and the union of two parts.
* `Collected.eq_zero`: if the numbers of the parts add up to zero, the sum of the means is zero.
-/

@[expose] public section

open Finset

namespace Rows

variable {n : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph n V)

/-! ### Values of polynomials -/

/-- The place number `p`. -/
def place [NeZero n] (p : ℕ) : Place n :=
  (Fin.ofNat 3 (p / (2 * n)), Fin.ofNat n (p / 2), Fin.ofNat 2 p)

/-- The number of a place. -/
def placeNum (a : Place n) : ℕ := 2 * n * a.1 + 2 * a.2.1 + a.2.2

lemma placeNum_lt (a : Place n) : placeNum a < 6 * n := by
  obtain ⟨s, r, i⟩ := a
  simp only [placeNum]
  fin_cases s <;> simp <;> omega

variable [NeZero n]

lemma place_placeNum (a : Place n) : place (placeNum a) = a := by
  obtain ⟨s, r, i⟩ := a
  have h : placeNum (s, r, i) = 2 * (n * s + r) + i := by simp only [placeNum]; ring
  have h2 : (2 * (n * s + r) + i) / 2 = n * (s : ℕ) + r := by omega
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp only [place, Fin.val_ofNat, h]
  · rw [← Nat.div_div_eq_div_mul, h2, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt r.2,
      add_zero, Nat.mod_eq_of_lt s.2]
  · rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  · omega

lemma placeNum_place {p : ℕ} (hp : p < 6 * n) : placeNum (place p : Place n) = p := by
  have h1 : p / (2 * n) < 3 := (Nat.div_lt_iff_lt_mul (by have := NeZero.pos n; omega)).mpr
    (by linarith)
  have h2 : p / (2 * n) = p / 2 / n := (Nat.div_div_eq_div_mul _ _ _).symm
  have h3 := Nat.div_add_mod (p / 2) n
  simp only [placeNum, place, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt h1, h2, mul_assoc]
  omega

/-- The place of a position in a row of a part. -/
lemma place_fst {p k : ℕ} (hp : p < 2 * n * k) (hk : k ≤ 3) : ((place p : Place n).1 : ℕ) < k := by
  have h : p / (2 * n) < k := Nat.div_lt_of_lt_mul hp
  simpa only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (h.trans_le hk)] using h

/-- The product of `c` over the pairs. -/
noncomputable def pairProd (L : List Pair) (y : Place n → V) : ℝ :=
  (L.map fun e ↦ G.c (y (place e.1)) (y (place e.2))).prod

/-- The value of a polynomial for the draw `y`. -/
noncomputable def eval (p : Poly) (y : Place n → V) : ℝ :=
  (p.map fun t ↦ (t.1 : ℝ) * pairProd G t.2 y).sum

namespace Poly

variable (y : Place n → V)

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

lemma below_iff {b : ℕ} {p : Poly} :
    below b p = true ↔ ∀ t ∈ p, ∀ e ∈ t.2, e.1 < b ∧ e.2 < b := by
  simp only [below, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq]

variable {G y} in
/-- The value depends only on the places that occur. -/
lemma eval_congr {b : ℕ} {p : Poly} (hp : below b p = true) {y' : Place n → V}
    (h : ∀ a < b, y (place a) = y' (place a)) : eval G p y = eval G p y' := by
  rw [below_iff] at hp
  unfold eval pairProd
  refine congrArg _ (List.map_congr_left fun t ht ↦ congrArg _ (congrArg _
    (List.map_congr_left fun e he ↦ ?_)))
  rw [h _ (hp t ht e he).1, h _ (hp t ht e he).2]

omit [Fintype V] in
lemma place_up {p : ℕ} (hp : p < 4 * n) :
    (place (up n p) : Place n) = ConflictGraph.swapParts (place p) := by
  have hn := NeZero.pos n
  rw [up]
  cases h : Nat.ble (2 * n) p
  · have h' : p < 2 * n := by
      by_contra hp
      exact absurd (Nat.ble_eq.mpr (not_lt.mp hp)) (by simp [h])
    rw [Bool.cond_false]
    simp [place, ConflictGraph.swapParts, Nat.div_eq_of_lt h']
  · have h' : 2 * n ≤ p := Nat.ble_eq.mp h
    rw [Bool.cond_true]
    have e1 : p / (2 * n) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e2 : (p + 2 * n) / (2 * n) = 2 := by rw [Nat.add_div_right _ (by omega), e1]
    have e3 : (p + 2 * n) / 2 = p / 2 + n := by omega
    refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only [place, ConflictGraph.swapParts, e1, e2]
      rfl
    · simp [place, ConflictGraph.swapParts, e3]
    · simp only [place, ConflictGraph.swapParts, Fin.val_ofNat]
      omega

lemma eval_shift {p : Poly} (hp : below (4 * n) p = true) :
    eval G (shift n p) y = eval G p (y ∘ ConflictGraph.swapParts) := by
  rw [below_iff] at hp
  unfold eval pairProd shift
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun t ht ↦ congrArg _ (congrArg _ ?_))
  rw [List.map_map]
  refine List.map_congr_left fun e he ↦ ?_
  simp only [Function.comp_apply, place_up (hp t ht e he).1, place_up (hp t ht e he).2]

lemma eval_flatMap {ι : Type*} (l : List ι) (f : ι → Poly) :
    eval G (l.flatMap f) y = (l.map fun i ↦ eval G (f i) y).sum := by
  induction l with
  | nil => simp [eval]
  | cons i l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

end Poly

lemma sum_map_range' (f : ℕ → ℝ) (a k : ℕ) :
    ((List.range' a k).map f).sum = ∑ r : Fin k, f (a + r) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range'_concat, ih, Fin.sum_univ_castSucc]

/-! ### The nonnegative terms -/

lemma allBelow_iff {k : ℕ} {f : ℕ → Bool} : allBelow k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih => rw [allBelow, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

lemma dot_eq {W : List ℕ} {n : ℕ} (hn : W.length ≤ n) (A B : List ℤ) :
    dot W A B = ∑ k ∈ range n, (W.getD k 0 : ℤ) * (A.getD k 0 * B.getD k 0) := by
  induction W generalizing n A B with
  | nil => simp [dot]
  | cons w W ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    cases A with
    | nil => simp [dot]
    | cons a A =>
      cases B with
      | nil => simp [dot]
      | cons b B =>
        rw [dot, ih (by simpa using hn), sum_range_succ', add_comm]
        simp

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

/-- The sum of the means of the polynomials of a list. -/
noncomputable def meanSum (l : List Poly) : ℝ := (l.map fun p ↦ G.mean (eval G p)).sum

lemma meanSum_append (l l' : List Poly) : meanSum G (l ++ l') = meanSum G l + meanSum G l' := by
  simp [meanSum]

lemma meanSum_map_range (f : ℕ → Poly) (n : ℕ) :
    meanSum G ((List.range' 0 n).map f) = ∑ i ∈ range n, G.mean (eval G (f i)) := by
  rw [← List.range_eq_range']
  induction n with
  | zero => simp [meanSum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, meanSum_append, ih, sum_range_succ]
    simp [meanSum]

lemma meanSum_flatMap_range (f : ℕ → List Poly) (n : ℕ) :
    meanSum G ((List.range' 0 n).flatMap f) = ∑ i ∈ range n, meanSum G (f i) := by
  rw [← List.range_eq_range']
  induction n with
  | zero => simp [meanSum]
  | succ n ih => rw [List.range_succ, List.flatMap_append, meanSum_append, ih, sum_range_succ]; simp

namespace Block

omit [NeZero n] in
lemma rows_append (b : Block n) (lo k m : ℕ) :
    b.rows lo k ++ b.rows (lo + k) m = b.rows lo (k + m) := by
  rw [rows, rows, rows, ← List.flatMap_append, List.range'_append_1]

variable {b : Block n}

/-- The mean of all terms of a block. -/
noncomputable def total (b : Block n) : ℝ := meanSum G (b.rows 0 b.funs.length)

/-- The mean of a block as a quadratic form in expectations. -/
lemma total_eq (h : b.valid = true) : b.total G =
    ∑ π, ∑ a, G.partProb π a * (eval G (Poly.pattern b.base b.avoid) (join a a a) *
      ∑ i ∈ range b.funs.length, ∑ j ∈ range (i + 1), (entry b.form i j : ℝ) *
        (G.partMean π a (eval G (b.fn i)) * G.partMean π a (eval G (b.fn j)))) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hroot, hfuns, -⟩ := h
  have hfn (i : ℕ) : Poly.below (4 * n) (b.fn i) = true := by
    unfold fn
    rw [List.getD_eq_getElem?_getD]
    cases hi : b.funs[i]? with
    | none => rfl
    | some p => exact hfuns p (List.mem_of_getElem? hi)
  have congr_root (a b' c : Part n → V) :
      ∀ p < 2 * n, join a b' c (place p) = join a a a (place p) := by
    intro p hp
    have : (place p : Place n).1 = 0 := Fin.val_eq_zero_iff.mp
      (Nat.lt_one_iff.mp (place_fst (by omega) (by norm_num)))
    simp [join, this]
  have congr_fn (a b' c : Part n → V) :
      ∀ p < 4 * n, join a b' c (place p) = join a b' b' (place p) := by
    intro p hp
    have : (place p : Place n).1 = 0 ∨ (place p : Place n).1 = 1 := by
      have := place_fst (n := n) (p := p) (k := 2) (by linarith) (by norm_num)
      generalize (place p : Place n).1 = s at this
      revert s
      decide
    rcases this with h | h <;> simp [join, h]
  rw [← G.mean_square (fun i j ↦ (entry b.form i j : ℝ))
    (fun a b' c ↦ Poly.eval_congr hroot (congr_root a b' c))
    (fun i a b' c ↦ Poly.eval_congr (hfn i) (congr_fn a b' c))]
  rw [total, rows, meanSum_flatMap_range]
  simp only [meanSum_map_range, ← ConflictGraph.mean_sum]
  refine congrArg _ (funext fun y ↦ ?_)
  simp only [pair, Poly.eval_mul, Poly.eval_smul, Poly.eval_shift G y (hfn _), mul_sum]

omit [NeZero n] in
/-- The form is a sum of squares. -/
lemma form_nonneg (h : b.valid = true) (A : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range b.funs.length, ∑ j ∈ range (i + 1),
      (entry b.form i j : ℝ) * (A i * A j) := by
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, allBelow_iff,
    decide_eq_true_eq] at h
  obtain ⟨⟨hden, hlen⟩, -, -, hform⟩ := h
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
    rw [dot_eq hlen] at this
    have := congrArg (Int.cast : ℤ → ℝ) this
    have e : ((bif Nat.beq j i then 1 else 2 : ℤ) : ℝ) = if j = i then 1 else 2 := by
      by_cases hji : j = i
      · simp [hji]
      · have : Nat.beq j i = false := by rwa [← Bool.not_eq_true, Nat.beq_eq]
        simp [this, hji]
    push_cast [e] at this
    rw [← mul_assoc, this, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ ↦ by simp only [entry]; ring
  rw [this]
  positivity

lemma total_nonneg (h : b.valid = true) : 0 ≤ b.total G := by
  rw [total_eq G h]
  exact sum_nonneg fun π _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (G.partProb_nonneg π a)
    (mul_nonneg (Poly.eval_pattern_nonneg G _ _ _) (form_nonneg h _))

end Block

/-! ### Comparison of coefficients -/

open scoped Classical in
/-- The product of `c` over a set of pairs. -/
noncomputable def maskValue (M : ℕ) (y : Place n → V) : ℝ :=
  if ∀ i, M.testBit i = true → G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 1
  then 1 else 0

lemma c_code {p q : ℕ} (hp : p < 6 * n) (hq : q < 6 * n) (y : Place n → V) :
    G.c (y (place (code n p q / (6 * n)))) (y (place (code n p q % (6 * n)))) =
      G.c (y (place p)) (y (place q)) := by
  have : code n p q = bif Nat.ble p q then 6 * n * p + q else 6 * n * q + p := rfl
  rw [this]
  cases Nat.ble p q
  · rw [Bool.cond_false, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hp,
      Nat.mod_eq_of_lt hp, add_zero]
    exact G.c_symm _ _
  · rw [Bool.cond_true, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hq,
      Nat.mod_eq_of_lt hq, add_zero]

lemma maskValue_lor (M i : ℕ) (y : Place n → V) : maskValue G (M ||| 1 <<< i) y =
    G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) * maskValue G M y := by
  let P (j : ℕ) : Prop := G.c (y (place (j / (6 * n)))) (y (place (j % (6 * n)))) = 1
  have : (∀ j, (M ||| 1 <<< i).testBit j = true → P j) ↔
      P i ∧ ∀ j, M.testBit j = true → P j := by
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h i (.inr rfl), fun j hj ↦ h j (.inl hj)⟩,
      fun h j hj ↦ hj.elim (h.2 j) fun e ↦ e ▸ h.1⟩
  unfold maskValue
  split_ifs with h1 h2 h2
  · rw [show G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 1 from (this.mp h1).1,
      one_mul]
  · exact absurd (this.mp h1).2 h2
  · have h : G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 0 ∨ P i := G.c_eq _ _
    rw [h.resolve_right fun h ↦ h1 (this.mpr ⟨h, h2⟩), zero_mul]
  · rw [mul_zero]

lemma maskValue_maskOf {x : ℕ} {σ : Equiv.Perm (Place n)}
    (hσ : ∀ p < 6 * n, digit x p < 6 * n ∧ place (digit x p) = σ (place p))
    {L : List Pair} (hL : ∀ e ∈ L, e.1 < 6 * n ∧ e.2 < 6 * n) (y : Place n → V) :
    maskValue G (maskOf n x L) y = pairProd G L (y ∘ σ) := by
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

/-! ### The parts of the comparison -/

/-- The mean of the list `l` is a combination of the representatives, and the coefficients are at
most `bound` and are the digits of `value`. -/
def Collected (F : Frame n) (l : List Poly) (value : ℤ) (bound : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, value = ∑ i ∈ range F.numReps, a i * (2 ^ F.digitBits) ^ i ∧
    (∀ i, |a i| ≤ bound) ∧
    meanSum G l = ∑ i ∈ range F.numReps, a i * G.mean (maskValue G (F.reps.get i))

variable {G} in
lemma Collected.append {F : Frame n} {l l' : List Poly} {v v' : ℤ} {s s' : ℕ}
    (h : Collected G F l v s) (h' : Collected G F l' v' s') :
    Collected G F (l ++ l') (v + v') (s + s') := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain ⟨a', h1', h2', h3'⟩ := h'
  refine ⟨fun i ↦ a i + a' i, ?_, fun i ↦ ?_, ?_⟩
  · rw [h1, h1', ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add (h2 i) (h2' i))
  · rw [meanSum_append, h3, h3', ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by push_cast; ring

variable {G} in
lemma Collected.rows {F : Frame n} {b : Block n} {k m : ℕ} {v v' : ℤ} {s s' : ℕ}
    (h : Collected G F (b.rows 0 k) v s) (h' : Collected G F (b.rows k m) v' s') :
    Collected G F (b.rows 0 (k + m)) (v + v') (s + s') := by
  have e := Block.rows_append b 0 k m
  rw [Nat.zero_add] at e
  exact e ▸ h.append h'

variable {G} in
/-- **Soundness of the comparison.** -/
theorem Collected.eq_zero {F : Frame n} {l : List Poly} {v : ℤ} {s : ℕ} (h : Collected G F l v s)
    (hv : v = 0) (hs : s < 2 ^ F.digitBits) : meanSum G l = 0 := by
  obtain ⟨a, h1, h2, h3⟩ := h
  rw [hv] at h1
  have := digits_eq_zero (B := 2 ^ F.digitBits)
    (fun i ↦ (h2 i).trans_lt (by exact_mod_cast hs)) h1.symm
  rw [h3]
  exact sum_eq_zero fun i hi ↦ by rw [this i (mem_range.mp hi)]; simp

namespace Frame

variable {F : Frame n}

/-- The permutation number `j` as a permutation of the places. -/
lemma exists_perm {j : ℕ} (h : F.permValid j = true) :
    ∃ (σ : Equiv.Perm (Place n)) (τ : Equiv.Perm (Fin n)), (∀ a, (σ a).2.1 = τ a.2.1) ∧
      ∀ p < 6 * n, digit (F.places.get j) p < 6 * n ∧
        place (digit (F.places.get j) p) = σ (place p) := by
  simp only [permValid, Bool.and_eq_true, allBelow_iff, Nat.blt_eq, Nat.beq_eq] at h
  let σ (a : Place n) : Place n := place (digit (F.places.get j) (placeNum a))
  let τ (r : Fin n) : Fin n := (σ (0, r, 0)).2.1
  have hσ : Function.Injective σ := fun a b hab ↦ by
    have ha := h _ (placeNum_lt a)
    have hb := h _ (placeNum_lt b)
    have e := congrArg placeNum hab
    simp only [σ, placeNum_place ha.1, placeNum_place hb.1] at e
    have := ha.2.1.symm.trans ((congrArg (digit (F.placesInv.get j)) e).trans hb.2.1)
    rw [← place_placeNum a, this, place_placeNum]
  have hσ' := Finite.injective_iff_bijective.mp hσ
  have key (p : ℕ) : ((place p : Place n).2.1 : ℕ) = rowOf n p := rfl
  have first (a : Place n) : 2 * rowOf n (placeNum a) = placeNum (0, a.2.1, 0) := by
    rw [← key, place_placeNum]
    simp [placeNum]
  have hrow (a : Place n) : (σ a).2.1 = τ a.2.1 := by
    have h1 := (h _ (placeNum_lt a)).2.2
    change rowOf n _ = rowOf n (digit _ (2 * rowOf n (placeNum a))) at h1
    rw [first a] at h1
    exact Fin.ext ((key _).trans (h1.trans (key _).symm))
  have hτ : Function.Surjective τ := fun r ↦ by
    obtain ⟨a, ha⟩ := hσ'.2 (0, r, 0)
    exact ⟨a.2.1, by rw [← hrow, ha]⟩
  refine ⟨Equiv.ofBijective σ hσ', Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hτ),
    hrow, fun p hp ↦ ⟨(h p hp).1, ?_⟩⟩
  simp only [Equiv.ofBijective_apply, σ, placeNum_place hp]

/-- The collected coefficients `a` of the representatives. -/
lemma exists_coeff (hF : ∀ j < F.numPerms, F.permValid j = true) (p : Poly) (w : ℕ)
    (hp : p.below (6 * n) = true) (h : F.matched p w = true) :
    ∃ a : ℕ → ℤ, (F.total Int.toNat p w : ℤ) - F.total (fun a ↦ (-a).toNat) p w =
        ∑ i ∈ range F.numReps, a i * (2 ^ F.digitBits) ^ i ∧
      (∀ i, |a i| ≤ p.size) ∧
      G.mean (eval G p) = ∑ i ∈ range F.numReps, a i * G.mean (maskValue G (F.reps.get i)) := by
  induction p generalizing w with
  | nil => exact ⟨0, by simp [total], by simp [Poly.size], by simp [eval, ConflictGraph.mean]⟩
  | cons t p ih =>
    simp only [matched, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨hi, hj, hm⟩, h⟩ := h
    rw [Poly.below_iff] at hp
    obtain ⟨a, h1, h2, h3⟩ := ih _ (Poly.below_iff.mpr fun t ht ↦ hp t (.tail _ ht)) h
    obtain ⟨σ, τ, hτ, hσ⟩ := exists_perm (hF _ hj)
    have value : G.mean (maskValue G (F.reps.get (Nat.mod w 4096))) = G.mean (pairProd G t.2) := by
      rw [← hm, ← G.mean_comp σ τ hτ (pairProd G t.2)]
      exact congrArg _ (funext fun y ↦ maskValue_maskOf G hσ (hp t List.mem_cons_self) y)
    generalize hw : Nat.mod w 4096 = k at *
    have hk : k ∈ range F.numReps := mem_range.mpr hi
    refine ⟨fun i ↦ (if i = k then t.1 else 0) + a i, ?_, fun i ↦ ?_, ?_⟩
    · have total_cons (f : ℤ → ℕ) : (F.total f (t :: p) w : ℤ) =
          f t.1 * (2 ^ F.digitBits) ^ k + F.total f p (Nat.div w 16777216) := by
        change ((f t.1 <<< (F.digitBits * Nat.mod w 4096) + F.total f p _ : ℕ) : ℤ) = _
        rw [hw, Nat.shiftLeft_eq, pow_mul]
        push_cast
        rfl
      have hz : ((t.1.toNat : ℕ) : ℤ) - ((-t.1).toNat : ℕ) = t.1 := Int.toNat_sub_toNat_neg t.1
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hk, ite_true, ← h1]
      rw [total_cons, total_cons]
      linear_combination (2 ^ F.digitBits) ^ k * hz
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

/-- A checked part. -/
lemma collected (hF : F.valid = true) {l : List Poly} {W : List ℕ} {value : ℤ} {bound : ℕ}
    (h : F.check l W value bound = true) : Collected G F l value bound := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨hm, hs, hv⟩ := h
  simp only [valid, allBelow_iff] at hF
  suffices Collected G F l ((F.totals Int.toNat l W : ℤ) -
      F.totals (fun a ↦ (-a).toNat) l W) (sizes l) by
    obtain ⟨a, h1, h2, h3⟩ := this
    exact ⟨a, hv.symm.trans h1, fun i ↦ (h2 i).trans (by exact_mod_cast hs), h3⟩
  clear hs hv
  induction l generalizing W with
  | nil => exact ⟨0, by simp [totals], by simp [sizes], by simp [meanSum]⟩
  | cons p l ih =>
    simp only [allMatched, Bool.and_eq_true] at hm
    obtain ⟨a, h1, h2, h3⟩ := exists_coeff G hF p _ hm.1.1 hm.1.2
    have hp : Collected G F [p] ((F.total Int.toNat p (W.headD 0) : ℤ) -
        F.total (fun a ↦ (-a).toNat) p (W.headD 0)) p.size := ⟨a, h1, h2, by simp [meanSum, h3]⟩
    have := hp.append (ih hm.2)
    have e (f : ℤ → ℕ) : (F.totals f (p :: l) W : ℤ) =
        F.total f p (W.headD 0) + F.totals f l W.tail := by
      change ((F.total f p _ + F.totals f l _ : ℕ) : ℤ) = _
      push_cast
      rfl
    rw [e, e, add_sub_add_comm]
    exact this

end Frame

end Rows
