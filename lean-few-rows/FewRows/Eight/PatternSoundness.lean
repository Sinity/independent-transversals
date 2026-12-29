module

public import FewRows.Eight.PatternChecker
public import FewRows.Soundness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker for exact patterns

* `ConflictGraph.keyMean`: the probability of the pattern with a given key, summed over all orders
  of the rows, with one factor `1 / 2 - conflict mass of x` per retained mark. It is nonnegative.
* `Represents.nonneg`: if no coefficient in a table is negative, the represented sum is nonnegative.
* `keyMean_image`: renumbering the labels does not change the probability.
* `run_represents`: the coefficients added for a list of groups stand for `groupPart`.
* `sum_groupPart`: the parts for all tables add up to minus the sum of the weights times the
  probabilities of the group with one more factor.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n] (G : ConflictGraph V (Fin n))

namespace ConflictGraph

variable {K : ℕ}

/-- The weight of the labels in conflict with `u`. -/
noncomputable def mass (u : V) : ℝ := ∑ v, G.weight v * G.c u v

open scoped Classical in
/-- `1` if exactly the labels `i < j` with `S i j` are in conflict, and `0` otherwise. -/
noncomputable def indicator (S : ℕ → ℕ → Prop) (y : Fin K → V) : ℝ :=
  if ∀ i j : Fin K, i < j → (G.c (y i) (y j) = 1 ↔ S i j) then 1 else 0

/-- The factor `1 / 2 - conflict mass of x` for `mark = x + 1`, and `1` for `mark = 0`. -/
noncomputable def singleFactor (mark : ℕ) (y : Fin K → V) : ℝ :=
  if h : 0 < mark ∧ mark ≤ K then 1 / 2 - G.mass (y ⟨mark - 1, by omega⟩) else 1

/-- Each digit contributes independently, so a repeated slot gives a square. -/
noncomputable def factor (mark : ℕ) (y : Fin K → V) : ℝ :=
  G.singleFactor (mark % 8) y * G.singleFactor (mark / 8) y

omit [NeZero n] in
@[simp] lemma singleFactor_zero (y : Fin K → V) : G.singleFactor 0 y = 1 := by
  simp [singleFactor]

omit [NeZero n] in
@[simp] lemma factor_zero (y : Fin K → V) : G.factor 0 y = 1 := by
  simp [factor]

omit [NeZero n] in
lemma factor_single {a : ℕ} (ha : a < 8) (y : Fin K → V) :
    G.factor a y = G.singleFactor a y := by
  rw [factor, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, singleFactor_zero, mul_one]

omit [NeZero n] in
/-- Sorting only exchanges the two factors. No distinctness assumption is needed. -/
lemma factor_packMarks {a b : ℕ} (ha : a < 8) (hb : b < 8) (y : Fin K → V) :
    G.factor (packMarks a b) y = G.singleFactor a y * G.singleFactor b y := by
  have pair (i j : ℕ) (hi : i < 8) :
      G.factor (Nat.add i (Nat.mul 8 j)) y = G.singleFactor i y * G.singleFactor j y := by
    change G.factor (i + 8 * j) y = _
    rw [factor, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hi, zero_add]
  unfold packMarks
  cases (Nat.beq b 0 || Nat.ble a b)
  · rw [Bool.cond_false, pair b a hb, mul_comm]
  · exact pair a b ha

/-- The probability of a pattern with retained factors, summed over all orders of the rows. -/
noncomputable def patternMean (ρ : Fin K → Fin n) (S : ℕ → ℕ → Prop) (mark : ℕ) : ℝ :=
  G.mean ρ fun y ↦ G.indicator S y * G.factor mark y

/-- The row of every label, given by the digits in base `8`. -/
def rowsFn (n K : ℕ) [NeZero n] (x : ℕ) (i : Fin K) : Fin n := Fin.ofNat n (octal x i)

/-- The probability of the pattern with a given key, with its factor. -/
noncomputable def keyMean (K key : ℕ) : ℝ :=
  G.patternMean (rowsFn n K (key >>> 56)) (fun i j ↦ key.testBit (8 * i + j) = true) (key >>> 80)

open scoped Classical in
omit [NeZero n] in
lemma indicator_congr {S S' : ℕ → ℕ → Prop} {y y' : Fin K → V}
    (h : (∀ i j : Fin K, i < j → (G.c (y i) (y j) = 1 ↔ S i j)) ↔
      ∀ i j : Fin K, i < j → (G.c (y' i) (y' j) = 1 ↔ S' i j)) :
    G.indicator S y = G.indicator S' y' :=
  if_congr h rfl rfl

omit [NeZero n] in
lemma indicator_nonneg (S : ℕ → ℕ → Prop) (y : Fin K → V) : 0 ≤ G.indicator S y := by
  unfold indicator; split_ifs <;> norm_num

omit [NeZero n] in
lemma singleFactor_nonneg (mark : ℕ) (y : Fin K → V) : 0 ≤ G.singleFactor mark y := by
  unfold singleFactor
  split_ifs
  · exact sub_nonneg.mpr (G.sum_c_le _)
  · exact zero_le_one

omit [NeZero n] in
lemma factor_nonneg (mark : ℕ) (y : Fin K → V) : 0 ≤ G.factor mark y :=
  mul_nonneg (G.singleFactor_nonneg _ y) (G.singleFactor_nonneg _ y)

omit [NeZero n] in
lemma mean_nonneg (ρ : Fin K → Fin n) {f : (Fin K → V) → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ G.mean ρ f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (G.drawProb_nonneg ρ _ _) (h _)

omit [NeZero n] in
lemma patternMean_nonneg (ρ : Fin K → Fin n) (S : ℕ → ℕ → Prop) (mark : ℕ) :
    0 ≤ G.patternMean ρ S mark :=
  G.mean_nonneg ρ fun y ↦ mul_nonneg (G.indicator_nonneg S y) (G.factor_nonneg mark y)

lemma keyMean_nonneg (K key : ℕ) : 0 ≤ G.keyMean K key := G.patternMean_nonneg _ _ _

omit [NeZero n] in
/-- Only draws from the right rows matter. -/
lemma mean_congr (ρ : Fin K → Fin n) {f g : (Fin K → V) → ℝ}
    (h : ∀ (π : Equiv.Perm (Fin n)) y, (∀ p, G.row (y p) = π (ρ p)) → f y = g y) :
    G.mean ρ f = G.mean ρ g := by
  unfold mean
  refine sum_congr rfl fun π _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ p, G.row (y p) = π (ρ p)
  · rw [h π y hy]
  · push Not at hy
    obtain ⟨p, hp⟩ := hy
    have : G.drawProb ρ π y = 0 := prod_eq_zero (mem_univ p) (ite_eq_right hp)
    rw [this, zero_mul, zero_mul]

/-- Add a last label. -/
abbrev extend {α : Type*} (y : Fin K → α) (a : α) : Fin (K + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) y a

omit [NeZero n] in
lemma singleFactor_extend {d : ℕ} (hd : d ≤ K) (y : Fin K → V) (a : V) :
    G.singleFactor d (extend y a) = G.singleFactor d y := by
  unfold singleFactor
  by_cases h : 0 < d
  · rw [dite_eq_left ⟨h, hd.trans (Nat.le_succ K)⟩, dite_eq_left ⟨h, hd⟩]
    have e : (⟨d - 1, by omega⟩ : Fin (K + 1)) = Fin.castSucc ⟨d - 1, by omega⟩ := rfl
    rw [e, extend, Fin.snoc_castSucc]
  · rw [dite_eq_right fun h' ↦ h h'.1, dite_eq_right fun h' ↦ h h'.1]

omit [NeZero n] in
lemma mean_extend (ρ : Fin K → Fin n) (j : Fin n) (f : (Fin (K + 1) → V) → ℝ) :
    G.mean (extend ρ j) f =
      ∑ π, ∑ y, G.drawProb ρ π y * ∑ v, G.prob (π j) v * f (extend y v) := by
  unfold mean
  refine sum_congr rfl fun π _ ↦ ?_
  rw [← (Fin.snocEquiv fun _ : Fin (K + 1) ↦ V).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  change G.drawProb (extend ρ j) π (extend y v) * f (extend y v) = _
  have : G.drawProb (extend ρ j) π (extend y v) = G.drawProb ρ π y * G.prob (π j) v := by
    unfold drawProb
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [this]
  ring

/-- The mean of `f` times the weight of the conflicts of label `i` with one row. -/
noncomputable def rowMean (ρ : Fin K → Fin n) (f : (Fin K → V) → ℝ) (i : Fin K) (j : Fin n) : ℝ :=
  ∑ π, ∑ y, G.drawProb ρ π y * (f y * ∑ v, G.prob (π j) v * G.c (y i) v)

omit [NeZero n] in
/-- All rows without labels give the same. -/
lemma rowMean_eq (ρ : Fin K → Fin n) (f : (Fin K → V) → ℝ) (i : Fin K) {j j' : Fin n}
    (hj : ∀ p, ρ p ≠ j) (hj' : ∀ p, ρ p ≠ j') : G.rowMean ρ f i j = G.rowMean ρ f i j' := by
  unfold rowMean
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j j')) fun π ↦ ∑ y, G.drawProb ρ π y *
    (f y * ∑ v, G.prob (π j) v * G.c (y i) v)]
  refine sum_congr rfl fun π _ ↦ sum_congr rfl fun y _ ↦ ?_
  have : G.drawProb ρ (π * Equiv.swap j j') y = G.drawProb ρ π y := by
    unfold drawProb
    refine prod_congr rfl fun p _ ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hj p) (hj' p)]
  simp only [Equiv.coe_mulRight, this, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

omit [NeZero n] in
lemma sum_rowMean (ρ : Fin K → Fin n) (f : (Fin K → V) → ℝ) (i : Fin K) :
    ∑ j, G.rowMean ρ f i j = G.mean ρ fun y ↦ f y * G.mass (y i) := by
  unfold rowMean mean
  rw [sum_comm]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_mul]
  congr 1
  rw [Equiv.sum_comp π fun r ↦ G.prob r v]
  simp [prob]

/-- The rows from `u` on count as one row with multiplicity. -/
lemma sum_range_rowMean (ρ : Fin K → Fin n) (f : (Fin K → V) → ℝ) (i : Fin K) {u : ℕ}
    (hu : u < n) (hρ : ∀ p, (ρ p).val < u) :
    ∑ j ∈ range (u + 1), ((if j = u then n - j else 1 : ℕ) : ℝ) *
        G.rowMean ρ f i (Fin.ofNat n j) = G.mean ρ fun y ↦ f y * G.mass (y i) := by
  have val {j : ℕ} (hj : j < n) : (Fin.ofNat n j).val = j := Nat.mod_eq_of_lt hj
  have e : ∑ j, G.rowMean ρ f i j = ∑ j ∈ range n, G.rowMean ρ f i (Fin.ofNat n j) := by
    rw [← Fin.sum_univ_eq_sum_range fun j ↦ G.rowMean ρ f i (Fin.ofNat n j)]
    exact sum_congr rfl fun j _ ↦ congrArg _ (Fin.ext (val j.2).symm)
  rw [← sum_rowMean, e, sum_range_succ, ite_eq_left rfl]
  have split : range n = range (u + (n - u)) := by rw [Nat.add_sub_cancel' hu.le]
  rw [split, sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (mem_range.mp hj).ne, Nat.cast_one, one_mul]
  · rw [sum_congr rfl fun k hk ↦ ?_, sum_const, card_range, nsmul_eq_mul]
    rw [mem_range] at hk
    refine G.rowMean_eq ρ f i (fun p h ↦ ?_) fun p h ↦ ?_
    · have := hρ p
      rw [h, val (by omega)] at this
      omega
    · have := hρ p
      rw [h, val hu] at this
      omega

end ConflictGraph

/-! ### Tables -/

/-- The table `A` of coefficients for the keys `R` has the sum `x` when the keys have the values
`f`, and the coefficients in every leaf have sum at most `b`. -/
def Represents (B W : ℕ) (f : ℕ → ℝ) : Table ℕ → Table ℕ → ℕ → ℝ → Prop
  | .leaf R, .leaf a, b, x => ∃ d : ℕ → ℕ, a = ∑ i ∈ range (2 * 2 ^ W), d i * (2 ^ B) ^ i ∧
      ∑ i ∈ range (2 * 2 ^ W), d i ≤ b ∧
      x = ∑ i ∈ range (2 ^ W), ((d (2 * i) : ℝ) - d (2 * i + 1)) * f (R >>> (96 * i) % 2 ^ 96)
  | .node R₀ R₁, .node A₀ A₁, b, x => ∃ x₀ x₁, Represents B W f R₀ A₀ b x₀ ∧
      Represents B W f R₁ A₁ b x₁ ∧ x = x₀ + x₁
  | _, _, _, _ => False

namespace Represents

variable {B W : ℕ} {f : ℕ → ℝ}

lemma zero (R : Table ℕ) : Represents B W f R R.zero 0 0 := by
  induction R with
  | leaf R => exact ⟨0, by simp⟩
  | node l r hl hr => exact ⟨0, 0, hl, hr, (add_zero 0).symm⟩

lemma mono {R A : Table ℕ} {b b' : ℕ} {x : ℝ} (h : Represents B W f R A b x) (hb : b ≤ b') :
    Represents B W f R A b' x := by
  induction R generalizing A x with
  | leaf R =>
    cases A with
    | leaf a =>
      obtain ⟨d, h1, h2, h3⟩ := h
      exact ⟨d, h1, h2.trans hb, h3⟩
    | node => exact h.elim
  | node l r hl hr =>
    cases A with
    | leaf => exact h.elim
    | node =>
      obtain ⟨x₀, x₁, h0, h1, e⟩ := h
      exact ⟨x₀, x₁, hl h0, hr h1, e⟩

lemma cond_eq_some {α : Type} {c : Bool} {a b : α} (h : cond c (some a) none = some b) :
    c = true ∧ a = b := by
  cases c
  · cases h
  · exact ⟨rfl, Option.some_inj.mp h⟩

lemma exists_lt {R A : Table ℕ} {b : ℕ} {x x' : ℝ} (h : Represents B W f R A b x)
    (hb : b < 2 ^ B) (hx : x = x') : ∃ b < 2 ^ B, Represents B W f R A b x' :=
  ⟨b, hb, hx ▸ h⟩

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∑ i ∈ range (2 * k), g i = ∑ i ∈ range k, (g (2 * i) + g (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma put {R A A' : Table ℕ} {i key p q b : ℕ} {x : ℝ} (h : Represents B W f R A b x)
    (hA : FewRows.put W (Nat.mul 2 B) R A i key (Nat.add p (Nat.shiftLeft q B)) = some A') :
    Represents B W f R A' (b + (p + q)) (x + (p - q) * f key) := by
  induction R generalizing A A' i x with
  | leaf R =>
    cases A with
    | node => cases hA
    | leaf a =>
      obtain ⟨hc, rfl⟩ : _ ∧ Table.leaf (a + (p + q <<< B) <<< (2 * B * i)) = A' :=
        cond_eq_some hA
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.succ_eq_add_one,
        Nat.add_one_le_iff] at hc
      obtain ⟨hkey, hi, -⟩ := hc
      obtain ⟨d, rfl, h2, rfl⟩ := h
      have hkey : R >>> (96 * i) % 2 ^ 96 = key := hkey
      have i0 : 2 * i ∈ range (2 * 2 ^ W) := mem_range.mpr (by omega)
      have i1 : 2 * i + 1 ∈ range (2 * 2 ^ W) := mem_range.mpr (by omega)
      refine ⟨fun k ↦ d k + ((if k = 2 * i then p else 0) + if k = 2 * i + 1 then q else 0),
        ?_, ?_, ?_⟩
      · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', i0, i1, ite_true]
        congr 1
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← pow_mul, ← pow_mul]
        ring
      · simp only [sum_add_distrib, sum_ite_eq', i0, i1, ite_true]
        omega
      · have h1 (k : ℕ) : 2 * k + 1 ≠ 2 * i := by omega
        have h2 (k : ℕ) : 2 * k ≠ 2 * i + 1 := by omega
        have h3 (k : ℕ) : 2 * k = 2 * i ↔ k = i := by omega
        have h4 (k : ℕ) : 2 * k + 1 = 2 * i + 1 ↔ k = i := by omega
        simp only [h1, h2, h3, h4, ite_false, add_zero, zero_add]
        rw [← hkey]
        have : ((p : ℝ) - q) * f (R >>> (96 * i) % 2 ^ 96) = ∑ k ∈ range (2 ^ W),
            if k = i then ((p : ℝ) - q) * f (R >>> (96 * k) % 2 ^ 96) else 0 := by
          rw [sum_ite_eq', ite_eq_left (mem_range.mpr hi)]
        rw [this, ← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · push_cast; ring
        · push_cast; ring
  | node l r hl hr =>
    cases A with
    | leaf => cases hA
    | node A₀ A₁ =>
      obtain ⟨x₀, x₁, h0, h1, rfl⟩ := h
      unfold FewRows.put at hA
      dsimp only at hA
      cases hb : Nat.beq (Nat.mod i 2) 0
      · rw [hb, Bool.cond_false] at hA
        cases hr' : FewRows.put W (Nat.mul 2 B) r A₁ (Nat.div i 2) key
          (Nat.add p (Nat.shiftLeft q B)) with
        | none => rw [hr'] at hA; cases hA
        | some A₂ =>
          rw [hr'] at hA
          obtain rfl := Option.some_inj.mp hA
          exact ⟨x₀, _, h0.mono (Nat.le_add_right _ _), hr h1 hr', by ring⟩
      · rw [hb, Bool.cond_true] at hA
        cases hl' : FewRows.put W (Nat.mul 2 B) l A₀ (Nat.div i 2) key
          (Nat.add p (Nat.shiftLeft q B)) with
        | none => rw [hl'] at hA; cases hA
        | some A₂ =>
          rw [hl'] at hA
          obtain rfl := Option.some_inj.mp hA
          exact ⟨_, x₁, hl h0 hl', h1.mono (Nat.le_add_right _ _), by ring⟩

/-- A digit of a number in base `2 ^ B`. -/
lemma digit_eq {d : ℕ → ℕ} {k : ℕ} (hd : ∀ i < k, d i < 2 ^ B) {i : ℕ} (hi : i < k) :
    (∑ j ∈ range k, d j * (2 ^ B) ^ j) >>> (B * i) % 2 ^ B = d i := by
  have hB : 0 < 2 ^ B := by positivity
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  have split : ∑ j ∈ range k, d j * (2 ^ B) ^ j = ∑ j ∈ range i, d j * (2 ^ B) ^ j +
      (2 ^ B) ^ i * (d i + 2 ^ B * ∑ j ∈ range (k - i - 1), d (i + (j + 1)) * (2 ^ B) ^ j) := by
    have e : range k = range (i + (k - i - 1 + 1)) := by congr 1; omega
    rw [e, sum_range_add, sum_range_succ' _ (k - i - 1), mul_add, mul_sum, mul_sum]
    congr 1
    rw [add_comm]
    congr 1
    · rw [add_zero, mul_comm]
    · exact sum_congr rfl fun j _ ↦ by ring
  rw [split, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Certificate.digits_lt fun j hj ↦ hd j (hj.trans hi)), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd i hi)]

/-- If no coefficient is negative, the sum is nonnegative. -/
lemma nonneg {F : Format} {R A : Table ℕ} {b : ℕ} {x : ℝ}
    (h : Represents F.bits F.window f R A b x) (hb : b < 2 ^ F.bits) (hA : F.nonneg A = true)
    (hf : ∀ k, 0 ≤ f k) : 0 ≤ x := by
  induction R generalizing A x with
  | leaf R =>
    cases A with
    | node => exact h.elim
    | leaf a =>
      obtain ⟨d, rfl, h2, rfl⟩ := h
      have hd : ∀ i < 2 * 2 ^ F.window, d i < 2 ^ F.bits := fun i hi ↦
        (single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi)).trans_lt
          (h2.trans_lt hb)
      refine sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.mpr ?_) (hf _)
      rw [mem_range] at hi
      have := Certificate.allBelow_iff.mp hA i hi
      rw [Nat.ble_eq] at this
      have h0 := digit_eq hd (i := 2 * i) (by omega)
      have h1 := digit_eq hd (i := 2 * i + 1) (by omega)
      have : d (2 * i + 1) ≤ d (2 * i) := by rw [← h0, ← h1]; exact this
      exact_mod_cast this
  | node l r hl hr =>
    cases A with
    | leaf => exact h.elim
    | node A₀ A₁ =>
      obtain ⟨x₀, x₁, h0, h1, rfl⟩ := h
      have hA : F.nonneg A₀ = true ∧ F.nonneg A₁ = true := Bool.and_eq_true_iff.mp hA
      exact add_nonneg (hl h0 hA.1) (hr h1 hA.2)

end Represents

/-- A key with a positive coefficient has at most the value of the sum. -/
lemma Represents.le_of_positiveAt {F : Format} {f : ℕ → ℝ} {R A : Table ℕ} {b : ℕ} {x : ℝ}
    (h : Represents F.bits F.window f R A b x) (hb : b < 2 ^ F.bits) (hA : F.nonneg A = true)
    (hf : ∀ k, 0 ≤ f k) {i key : ℕ} (hi : F.positiveAt R A i key = true) : f key ≤ x := by
  induction R generalizing A i x with
  | leaf R =>
    cases A with
    | node => exact h.elim
    | leaf a =>
      obtain ⟨d, rfl, h2, rfl⟩ := h
      have hd : ∀ i < 2 * 2 ^ F.window, d i < 2 ^ F.bits := fun i hi ↦
        (single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi)).trans_lt
          (h2.trans_lt hb)
      have h0 {i : ℕ} (hi : i < 2 ^ F.window) := digit_eq hd (i := 2 * i) (by omega)
      have h1 {i : ℕ} (hi : i < 2 ^ F.window) := digit_eq hd (i := 2 * i + 1) (by omega)
      simp only [Format.positiveAt, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hi
      obtain ⟨hkey, hi, hpos⟩ := hi
      have hpos : d (2 * i + 1) + 1 ≤ d (2 * i) := by rw [← h0 hi, ← h1 hi]; exact hpos
      have hkey : R >>> (96 * i) % 2 ^ 96 = key := hkey
      have hpos' : (1 : ℝ) ≤ d (2 * i) - d (2 * i + 1) := by
        have : ((d (2 * i + 1) + 1 : ℕ) : ℝ) ≤ d (2 * i) := by exact_mod_cast hpos
        push_cast at this
        linarith
      refine le_trans ?_ (single_le_sum (fun i hi ↦ mul_nonneg (sub_nonneg.mpr ?_) (hf _))
        (mem_range.mpr hi))
      · rw [hkey]
        exact le_mul_of_one_le_left (hf _) hpos'
      · rw [mem_range] at hi
        have := Certificate.allBelow_iff.mp hA i hi
        rw [Nat.ble_eq] at this
        have : d (2 * i + 1) ≤ d (2 * i) := by rw [← h0 hi, ← h1 hi]; exact this
        exact_mod_cast this
  | node l r hl hr =>
    cases A with
    | leaf => exact h.elim
    | node A₀ A₁ =>
      obtain ⟨x₀, x₁, h0, h1, rfl⟩ := h
      have hA : F.nonneg A₀ = true ∧ F.nonneg A₁ = true := Bool.and_eq_true_iff.mp hA
      have p0 := h0.nonneg hb hA.1 hf
      have p1 := h1.nonneg hb hA.2 hf
      unfold Format.positiveAt at hi
      dsimp only at hi
      cases hm : Nat.beq (Nat.mod i 2) 0 <;> rw [hm] at hi
      · linarith [hr h1 hA.2 hi]
      · linarith [hl h0 hA.1 hi]

lemma andThen_eq_some {α : Type} {o : Option α} {f : α → Option α} {b : α}
    (h : andThen o f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

lemma Table.get_of_all {α : Type} {p : α → Bool} {t : Table α} (h : t.all p = true) (i : ℕ) :
    p (t.get i) = true := by
  induction t generalizing i with
  | leaf a => exact h
  | node l r hl hr =>
    have h : l.all p = true ∧ r.all p = true := Bool.and_eq_true_iff.mp h
    unfold Table.get
    cases Nat.beq (Nat.mod i 2) 0
    exacts [hr h.2 _, hl h.1 _]

/-! ### Keys -/

/-- The conflicts given by a list of edges. -/
def edgeSet (E : List ℕ) (i j : ℕ) : Prop := 6 * (8 * i + j) ∈ E

/-- The list has only edges between labels `i < j < K`. -/
def EdgesValid (K : ℕ) (E : List ℕ) : Prop := ∀ e ∈ E, ∃ i j, i < j ∧ j < K ∧ e = 6 * (8 * i + j)

lemma testBit_image (map : ℕ) (E : List ℕ) (acc b : ℕ) :
    (image map E acc).testBit b = true ↔
      acc.testBit b = true ∨ ∃ e ∈ E, map >>> e % 64 = b := by
  induction E generalizing acc with
  | nil => simp [image]
  | cons e E ih =>
    change (image map E (acc ||| 1 <<< (map >>> e % 64))).testBit b = true ↔ _
    rw [ih, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

lemma edgeCode_eq (a b : ℕ) : edgeCode a b = if a ≤ b then 8 * a + b else 8 * b + a := by
  unfold edgeCode
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, ite_eq_left h]; rfl
  · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true h), ite_eq_right h]; rfl

/-- **Renumbering does not change the probability.** -/
lemma ConflictGraph.keyMean_image {K : ℕ} (hK : K ≤ 8) {map start src mark : ℕ} {E : List ℕ}
    (hE : EdgesValid K E) (σ : Equiv.Perm (Fin K)) (τ : Equiv.Perm (Fin n))
    (hmap : ∀ i j : Fin K, i < j →
      map >>> (6 * (8 * i.val + j.val)) % 64 = edgeCode (σ i) (σ j))
    (low : start % 2 ^ 56 = 0)
    (rows : ∀ i, rowsFn n K (start >>> 56) (σ i) = τ (rowsFn n K src i))
    (factor : ∀ y, G.factor (start >>> 80) y = G.factor (K := K) mark (y ∘ σ)) :
    G.keyMean K (image map E start) = G.patternMean (rowsFn n K src) (edgeSet E) mark := by
  have code_lt {a b : Fin K} (h : a ≠ b) : edgeCode a b < 56 := by
    rw [edgeCode_eq]; have := a.2; have := b.2; have := Fin.val_ne_of_ne h; split_ifs <;> omega
  have images {e : ℕ} (he : e ∈ E) :
      ∃ i j : Fin K, i < j ∧ e = 6 * (8 * i + j) ∧ map >>> e % 64 = edgeCode (σ i) (σ j) := by
    obtain ⟨i, j, hij, hj, rfl⟩ := hE e he
    exact ⟨⟨i, hij.trans hj⟩, ⟨j, hj⟩, hij, rfl, hmap ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij⟩
  have low' {b : ℕ} (hb : b < 56) : start.testBit b = false := by
    have := Nat.testBit_mod_two_pow start 56 b
    rw [low, Nat.zero_testBit] at this
    simpa [hb] using this.symm
  have high {s : ℕ} (hs : 56 ≤ s) : image map E start >>> s = start >>> s := by
    refine Nat.eq_of_testBit_eq fun b ↦ ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.eq_iff_iff, testBit_image]
    refine or_iff_left ?_
    rintro ⟨e, he, h⟩
    obtain ⟨i, j, hij, -, h'⟩ := images he
    have := code_lt (σ.injective.ne hij.ne)
    omega
  unfold keyMean patternMean
  rw [high le_rfl, high (by norm_num), ← G.mean_comp σ τ rows]
  refine congrArg _ (funext fun y ↦ ?_)
  rw [factor]
  congr 1
  refine G.indicator_congr ?_
  -- the conflicts of the labels `i < j` before the renumbering
  have key (i j : Fin K) (hij : i < j) :
      (image map E start).testBit (edgeCode (σ i) (σ j)) = true ↔ edgeSet E i j := by
    rw [testBit_image, low' (code_lt (σ.injective.ne hij.ne))]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨i', j', hij', rfl, h'⟩ := images he
      rw [h', edgeCode_eq, edgeCode_eq] at h
      have h1 := (σ i).2; have h2 := (σ j).2; have h3 := (σ i').2; have h4 := (σ j').2
      have : (σ i' = σ i ∧ σ j' = σ j) ∨ (σ i' = σ j ∧ σ j' = σ i) := by
        simp only [Fin.ext_iff]
        split_ifs at h <;> omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← σ.injective h1, ← σ.injective h2]; exact he
      · rw [σ.injective h1, σ.injective h2] at hij'
        exact absurd hij' hij.not_gt
    · exact fun h ↦ ⟨_, h, hmap i j hij⟩
  constructor
  · intro h i j hij
    rw [← key i j hij, edgeCode_eq]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h' | h'
    · rw [ite_eq_left (Fin.le_def.mp h'.le)]
      exact h _ _ h'
    · rw [ite_eq_right (Nat.not_le.mpr (Fin.lt_def.mp h'))]
      rw [Function.comp_apply, Function.comp_apply, G.c_symm]
      exact h _ _ h'
  · intro h a b hab
    obtain ⟨i, rfl⟩ := σ.surjective a
    obtain ⟨j, rfl⟩ := σ.surjective b
    rcases lt_or_gt_of_ne (σ.injective.ne_iff.mp hab.ne) with h' | h'
    · have := (h i j h').trans (key i j h').symm
      rwa [edgeCode_eq, ite_eq_left (Fin.le_def.mp hab.le)] at this
    · have := (h j i h').trans (key j i h').symm
      rw [edgeCode_eq, ite_eq_right (Nat.not_le.mpr (Fin.lt_def.mp hab))] at this
      rwa [Function.comp_apply, Function.comp_apply, G.c_symm] at this

/-- Both digits refer to old slots. A nonzero mark leaves room for its image in base eight. -/
lemma validMark_bounds {K mark : ℕ} (h : validMark K mark = true) :
    mark % 8 ≤ K ∧ mark / 8 ≤ K ∧ (mark = 0 ∨ K ≤ 6) := by
  simp only [validMark, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with rfl | ⟨⟨⟨⟨hk, -⟩, a⟩, b⟩, -⟩
  · simp
  · exact ⟨a, b, .inr hk⟩

lemma Relabel.start_eq (r : Relabel) (mark : ℕ) : r.start mark =
    r.target + (packMarks (r.digit (mark % 8)) (r.digit (mark / 8))) <<< 80 := by
  unfold start
  by_cases h : mark = 0
  · rw [h, Nat.beq_refl, Bool.cond_true,
      show packMarks (r.digit (0 % 8)) (r.digit (0 / 8)) = 0 from rfl, Nat.zero_shiftLeft,
      Nat.add_zero]
  · rw [Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true h), Bool.cond_false]
    generalize 80 = b
    rfl

lemma octal_add_shift {a b i : ℕ} (hi : i < 8) :
    octal ((a + b <<< 80) >>> 56) i = octal (a >>> 56) i := by
  change ((a + b <<< 80) >>> 56) >>> (3 * i) % 8 = (a >>> 56) >>> (3 * i) % 8
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have : b * 2 ^ 80 = 2 ^ (56 + 3 * i) * (8 * (b * 2 ^ (21 - 3 * i))) := by
    have : 2 ^ 80 = 2 ^ (56 + 3 * i) * (8 * 2 ^ (21 - 3 * i)) := by
      rw [show 8 = 2 ^ 3 from rfl, ← pow_add, ← pow_add]; congr 1; omega
    rw [this]; ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- A valid renumbering gives the probability of the pattern as the value of its key. -/
lemma Relabel.keyMean_eq {K : ℕ} (hK : K ≤ 8) {r : Relabel} (hr : r.valid n K = true) {E : List ℕ}
    (hE : EdgesValid K E) {mark : ℕ} (hm : mark % 8 ≤ K ∧ mark / 8 ≤ K ∧
      (mark = 0 ∨ K ≤ 7)) :
    G.keyMean K (image r.map E (r.start mark)) =
      G.patternMean (ConflictGraph.rowsFn n K r.src) (edgeSet E) mark := by
  simp only [valid, Bool.and_eq_true, Certificate.allBelow_iff, Nat.ble_eq, Nat.beq_eq,
    Nat.succ_eq_add_one, Nat.add_one_le_iff] at hr
  obtain ⟨⟨low, lt⟩, hrow, h⟩ := hr
  let τ₀ (i : Fin n) : Fin n := ⟨octal r.rows i, (hrow i i.2).1⟩
  let σ₀ (i : Fin K) : Fin K := ⟨octal r.labels i, (h i i.2).1.1⟩
  have hτ : Function.Injective τ₀ := fun a b hab ↦ Fin.ext <|
    (hrow a a.2).2.symm.trans ((congrArg (octal r.rowsInv) (congrArg Fin.val hab)).trans
      (hrow b b.2).2)
  have hσ : Function.Injective σ₀ := fun a b hab ↦ Fin.ext <|
    (h a a.2).1.2.symm.trans ((congrArg (octal r.labelsInv) (congrArg Fin.val hab)).trans
      (h b b.2).1.2)
  let τ := Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.mp hτ)
  let σ := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ)
  refine G.keyMean_image hK hE σ τ (fun i j hij ↦ (h j j.2).2.2 i hij) ?_ (fun i ↦ ?_) fun y ↦ ?_
  · rw [r.start_eq, Nat.shiftLeft_eq, show 2 ^ 80 = 2 ^ 56 * 2 ^ 24 by norm_num,
      ← mul_assoc, mul_right_comm, Nat.add_mul_mod_self_right]
    exact low
  · have e : octal (r.start mark >>> 56) (σ i) = octal (r.target >>> 56) (σ i) := by
      rw [r.start_eq, octal_add_shift (by have := (σ i).2; omega)]
    have h1 : octal (r.target >>> 56) (octal r.labels i) = octal r.rows (octal r.src i) :=
      (h i i.2).2.1.2
    have h2 := (h i i.2).2.1.1
    ext
    change octal (r.start mark >>> 56) (σ i) % n = octal r.rows (octal r.src i % n)
    rw [e, Nat.mod_eq_of_lt h2]
    change octal (r.target >>> 56) (octal r.labels i) % n = _
    rw [h1, Nat.mod_eq_of_lt (hrow _ h2).1]
  · rw [r.start_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
    rcases hm with ⟨ha, hb, rfl | hk⟩
    · change G.factor 0 y = G.factor 0 (y ∘ σ)
      simp
    have digit (d : ℕ) (hd : d ≤ K) :
        r.digit d < 8 ∧ G.singleFactor (r.digit d) y = G.singleFactor d (y ∘ σ) := by
      by_cases hz : d = 0
      · rw [hz, show r.digit 0 = 0 from rfl]
        simp
      have h1 := (h (d - 1) (by omega)).1.1
      have eq : r.digit d = octal r.labels (d - 1) + 1 := by
        unfold digit
        rw [Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true hz), Bool.cond_false,
          Nat.succ_eq_add_one, Nat.pred_eq_sub_one]
      rw [eq]
      refine ⟨by omega, ?_⟩
      unfold ConflictGraph.singleFactor
      rw [dite_eq_left (show 0 < octal r.labels (d - 1) + 1 ∧ _ ≤ K from ⟨Nat.succ_pos _, h1⟩),
        dite_eq_left (show 0 < d ∧ d ≤ K from ⟨Nat.pos_of_ne_zero hz, hd⟩)]
      exact congrArg (fun z ↦ 1 / 2 - G.mass (y z)) (Fin.ext (Nat.add_sub_cancel _ 1))
    rw [G.factor_packMarks (digit _ ha).1 (digit _ hb).1, (digit _ ha).2, (digit _ hb).2]
    rfl

/-! ### Extensions by one label -/

/-- The weight of a label with its sign. -/
def Label.value (l : Label) : ℝ := if l.neg then -l.weight else l.weight

/-- The base with its sign. -/
def Base.signed (b : Base) : ℝ := if b.neg then -b.value else b.value

namespace ConflictGraph

variable {K : ℕ}

/-- Exactly the conflicts in `E`, for all pairs among the first `K` labels and for the pairs of the
last label with the first `t` labels. -/
def Agree (E : List ℕ) (t : ℕ) (y : Fin (K + 1) → V) : Prop :=
  ∀ i j : Fin (K + 1), i < j → (j.val < K ∨ i.val < t) → (G.c (y i) (y j) = 1 ↔ edgeSet E i j)

/-- The weights of the labels in `L`, which start at label `t`, times the conflicts with the last
label. Labels in row `j` are left out. -/
noncomputable def newSum (j : ℕ) (y : Fin (K + 1) → V) : ℕ → List Label → ℝ
  | _, [] => 0
  | t, l :: L => (if l.row = j then 0 else
      l.value * G.c (y (Fin.ofNat (K + 1) t)) (y (Fin.last K))) + newSum j y (t + 1) L

omit [NeZero n] in
lemma agree_succ {E : List ℕ} {t : ℕ} (ht : t < K) (y : Fin (K + 1) → V) :
    G.Agree E (t + 1) y ↔ G.Agree E t y ∧
      (G.c (y (Fin.ofNat (K + 1) t)) (y (Fin.last K)) = 1 ↔ edgeSet E t K) := by
  have ht' : (Fin.ofNat (K + 1) t).val = t := Nat.mod_eq_of_lt (by omega)
  constructor
  · refine fun h ↦ ⟨fun i j hij h' ↦ h i j hij (h'.imp_right Nat.lt_succ_of_lt), ?_⟩
    have := h (Fin.ofNat (K + 1) t) (Fin.last K) (by rw [Fin.lt_def, ht']; exact ht)
      (.inr (by rw [ht']; exact Nat.lt_succ_self t))
    rwa [ht'] at this
  · rintro ⟨h, h'⟩ i j hij hor
    by_cases hc : j.val < K ∨ i.val < t
    · exact h i j hij hc
    · obtain rfl : i = Fin.ofNat (K + 1) t := Fin.ext (by rw [ht']; omega)
      obtain rfl : j = Fin.last K := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      rwa [ht']

omit [NeZero n] in
lemma agree_cons {E : List ℕ} {t : ℕ} (hK : K ≤ 7) (y : Fin (K + 1) → V) :
    G.Agree (6 * (8 * t + K) :: E) t y ↔ G.Agree E t y := by
  refine forall₄_congr fun i j hij h ↦ ?_
  have : edgeSet (6 * (8 * t + K) :: E) i j ↔ edgeSet E i j := by
    refine List.mem_cons.trans (or_iff_right fun e ↦ ?_)
    have := i.2; have := j.2
    omega
  rw [this]

end ConflictGraph

section Run

variable {F : Format} {relabel : Table Relabel} {R : Table ℕ} {K : ℕ}

open scoped Classical in
lemma expand_represents (good : F.Good n K relabel)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) {src mark witness j mult : ℕ}
    (hmark : validMark K mark = true) (hj : octal src K = j) {L : List Label} {t : ℕ} (ht : t + L.length = K)
    (hL : ∀ k (h : k < L.length), octal src (t + k) = L[k].row) {E : List ℕ}
    (hE : EdgesValid (K + 1) E) (fresh : ∀ i, t ≤ i → ¬ edgeSet E i K) {p q o b : ℕ}
    {A A' : Table ℕ} {x : ℝ}
    (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x)
    (hA : F.expand relabel R src mark witness j mult L (6 * (8 * t + K)) E p q o A = some A') :
    Represents F.bits F.window (G.keyMean (K + 1)) R A'
      (b + 2 ^ L.length * (p + q + mult * weightSum L))
      (x + G.mean (ConflictGraph.rowsFn n (K + 1) src) fun y ↦
        (if G.Agree E t y then 1 else 0) * (p - q + mult * G.newSum j y t L) *
          G.factor mark y) := by
  induction L generalizing t E p q o A A' b x with
  | nil =>
    obtain rfl : t = K := by simpa using ht
    simp only [ConflictGraph.newSum, mul_zero, add_zero]
    have all (y : Fin (t + 1) → V) : (if G.Agree E t y then 1 else 0 : ℝ) =
        G.indicator (edgeSet E) y := by
      refine if_congr (forall₃_congr fun i j hij ↦ ?_) rfl rfl
      exact forall_prop_of_true (.inr (by have := j.2; have := Fin.lt_def.mp hij; omega))
    have value : (G.mean (ConflictGraph.rowsFn n (t + 1) src) fun y ↦
        (if G.Agree E t y then 1 else 0) * ((p : ℝ) - q) * G.factor mark y) =
        (p - q) * G.patternMean (ConflictGraph.rowsFn n (t + 1) src) (edgeSet E) mark := by
      unfold ConflictGraph.patternMean
      rw [← G.mean_mul_left]
      exact congrArg _ (funext fun y ↦ by rw [all]; ring)
    rw [value]
    unfold Format.expand Format.leaf at hA
    cases hpq : Nat.beq p q
    · rw [hpq, Bool.cond_false] at hA
      dsimp only at hA
      set r := relabel.get (Nat.div (Nat.mod (Nat.shiftRight witness (Nat.mul 48 o)) 281474976710656)
        16777216) with hr
      cases hsrc : Nat.beq r.src src
      · rw [hsrc] at hA; cases hA
      · rw [hsrc, Bool.cond_true] at hA
        have := h.put hA
        have valid : r.valid n (t + 1) = true := Table.get_of_all good.valid _
        have key := r.keyMean_eq G good.le valid hE (by
          obtain ⟨a, b, c⟩ := validMark_bounds hmark
          exact ⟨a.trans (Nat.le_succ _), b.trans (Nat.le_succ _), c.imp_right (by omega)⟩)
        rw [Nat.eq_of_beq_eq_true hsrc] at key
        rw [← key]
        exact this.mono (by simp [weightSum])
    · rw [hpq, Bool.cond_true] at hA
      obtain rfl := Option.some_inj.mp hA
      rw [Nat.eq_of_beq_eq_true hpq, sub_self, zero_mul, add_zero]
      exact h.mono (Nat.le_add_right _ _)
  | cons l L ih =>
    have htK : t < K := by rw [List.length_cons] at ht; omega
    have ht' : t + 1 + L.length = K := by rw [List.length_cons] at ht; omega
    have hL' : ∀ k (h : k < L.length), octal src (t + 1 + k) = L[k].row := fun k hk ↦ by
      rw [add_right_comm, add_assoc]
      exact hL (k + 1) (by simpa using hk)
    have next : Nat.add (6 * (8 * t + K)) 48 = 6 * (8 * (t + 1) + K) := by
      change _ + 48 = _; ring
    have fresh' : ∀ i, t + 1 ≤ i → ¬ edgeSet E i K := fun i hi ↦ fresh i (by omega)
    have edge : ¬ edgeSet E t K := fresh t le_rfl
    have hsum : weightSum (l :: L) = weightSum L + l.weight := rfl
    have hlen : 2 ^ (l :: L).length = 2 * 2 ^ L.length := by rw [List.length_cons, pow_succ']
    unfold Format.expand at hA
    rw [next] at hA
    cases hrow : Nat.beq l.row j
    · rw [hrow, Bool.cond_false] at hA
      obtain ⟨A₁, h1, h2⟩ := andThen_eq_some hA
      have hE' : EdgesValid (K + 1) (6 * (8 * t + K) :: E) := by
        rintro e he
        rcases List.mem_cons.mp he with rfl | he
        exacts [⟨t, K, htK, Nat.lt_succ_self K, rfl⟩, hE e he]
      have fresh'' : ∀ i, t + 1 ≤ i → ¬ edgeSet (6 * (8 * t + K) :: E) i K := fun i hi hmem ↦ by
        rcases List.mem_cons.mp hmem with e | he
        · omega
        · exact fresh i (by omega) he
      have hne : l.row ≠ j := fun e ↦ by rw [e, Nat.beq_refl] at hrow; cases hrow
      have r2 := ih ht' hL' hE' fresh'' (ih ht' hL' hE fresh' h h1) h2
      set p' := cond l.neg p (Nat.add p (Nat.mul mult l.weight)) with hp'
      set q' := cond l.neg (Nat.add q (Nat.mul mult l.weight)) q with hq'
      have sum_nat : p' + q' = p + q + mult * l.weight := by
        rw [hp', hq']
        cases l.neg
        · change p + mult * l.weight + q = _; ring
        · change p + (q + mult * l.weight) = _; ring
      have sum_real : (p' : ℝ) - q' = p - q + mult * l.value := by
        have mul_eq : ((Nat.mul mult l.weight : ℕ) : ℝ) = mult * l.weight := Nat.cast_mul _ _
        have add_eq (a b : ℕ) : ((Nat.add a b : ℕ) : ℝ) = a + b := Nat.cast_add _ _
        rw [hp', hq', Label.value]
        cases l.neg
        · simp only [Bool.cond_false, add_eq, mul_eq, Bool.false_eq_true, ite_false]; ring
        · simp only [Bool.cond_true, add_eq, mul_eq, ite_true]; ring
      have bound : b + 2 ^ L.length * (p + q + mult * weightSum L) +
          2 ^ L.length * (p' + q' + mult * weightSum L) ≤
          b + 2 ^ (l :: L).length * (p + q + mult * weightSum (l :: L)) := by
        rw [hsum, hlen, sum_nat]
        exact Nat.le.intro (k := 2 ^ L.length * (mult * l.weight)) (by ring)
      refine (congrArg (Represents _ _ _ R A' _) ?_).mpr (r2.mono bound)
      · rw [add_assoc, ← G.mean_add]
        congr 2
        ext y
        simp only [ConflictGraph.newSum, ite_eq_right hne]
        have cons_iff : G.Agree (6 * (8 * t + K) :: E) (t + 1) y ↔ G.Agree E t y ∧
            G.c (y (Fin.ofNat (K + 1) t)) (y (Fin.last K)) = 1 := by
          rw [G.agree_succ htK, G.agree_cons (by have := good.le; omega)]
          exact and_congr_right fun _ ↦ iff_true_right List.mem_cons_self
        have succ_iff : G.Agree E (t + 1) y ↔ G.Agree E t y ∧
            G.c (y (Fin.ofNat (K + 1) t)) (y (Fin.last K)) ≠ 1 := by
          rw [G.agree_succ htK]
          exact and_congr_right fun _ ↦ iff_false_right edge
        simp only [cons_iff, succ_iff, sum_real]
        by_cases hy : G.Agree E t y
        · rcases G.c_eq (y (Fin.ofNat (K + 1) t)) (y (Fin.last K)) with hc | hc
          · rw [hc]; simp [hy]
          · rw [hc, ite_eq_left hy, ite_eq_right fun h ↦ h.2 rfl, ite_eq_left ⟨hy, rfl⟩]
            ring
        · simp [hy]
    · rw [hrow, Bool.cond_true] at hA
      have hrow := Nat.eq_of_beq_eq_true hrow
      have r1 := ih ht' hL' hE fresh' h hA
      have value : (G.mean (ConflictGraph.rowsFn n (K + 1) src) fun y ↦
          (if G.Agree E t y then 1 else 0) * (p - q + mult * G.newSum j y t (l :: L)) *
            G.factor mark y) = G.mean (ConflictGraph.rowsFn n (K + 1) src) fun y ↦
          (if G.Agree E (t + 1) y then 1 else 0) * (p - q + mult * G.newSum j y (t + 1) L) *
            G.factor mark y := by
        refine G.mean_congr _ fun π y hy ↦ ?_
        have hc : G.c (y (Fin.ofNat (K + 1) t)) (y (Fin.last K)) = 0 := by
          refine loop _ _ ?_
          rw [hy, hy]
          have h1 : octal src (Fin.ofNat (K + 1) t).val = j := by
            rw [show (Fin.ofNat (K + 1) t).val = t from Nat.mod_eq_of_lt (by omega)]
            exact (hL 0 (by simp)).trans hrow
          have h2 : octal src (Fin.last K).val = j := hj
          unfold ConflictGraph.rowsFn
          rw [h1, h2]
        have iff : G.Agree E (t + 1) y ↔ G.Agree E t y := by
          rw [G.agree_succ htK, hc]
          exact and_iff_left (iff_of_false zero_ne_one edge)
        simp only [iff, ConflictGraph.newSum, hrow, ite_true, zero_add]
      rw [value]
      refine r1.mono (Nat.add_le_add_left ?_ _)
      rw [hsum, hlen, two_mul, add_mul]
      exact (Nat.mul_le_mul_left _ (by gcongr; omega)).trans (Nat.le_add_right _ _)

/-! ### Groups -/

lemma octal_eq (x i : ℕ) : octal x i = x / 8 ^ i % 8 := by
  change x >>> (3 * i) % 8 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

lemma octal_rowsOf {L : List Label} (hL : ∀ l ∈ L, l.row < 8) (j : ℕ) {i : ℕ}
    (hi : i < L.length) : octal (Format.rowsOf L + j * 8 ^ L.length) i = L[i].row := by
  induction L generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons l L ih =>
    have e : Format.rowsOf (l :: L) + j * 8 ^ (l :: L).length =
        l.row + 8 * (Format.rowsOf L + j * 8 ^ L.length) := by
      change l.row + 8 * Format.rowsOf L + _ = _
      rw [List.length_cons]; ring
    have hl := hL l List.mem_cons_self
    rw [e, octal_eq]
    cases i with
    | zero => simp only [pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
    | succ i =>
      have := ih (fun l hl ↦ hL l (.tail _ hl)) (i := i) (by simpa using hi)
      rw [octal_eq] at this
      rw [pow_succ', ← Nat.div_div_eq_div_mul, List.getElem_cons_succ, ← this]
      congr 2
      omega

lemma rowsOf_lt {L : List Label} (hL : ∀ l ∈ L, l.row < 8) :
    Format.rowsOf L < 8 ^ L.length := by
  induction L with
  | nil => exact Nat.one_pos
  | cons l L ih =>
    have := ih fun l hl ↦ hL l (.tail _ hl)
    have := hL l List.mem_cons_self
    change l.row + 8 * Format.rowsOf L < _
    rw [List.length_cons, pow_succ']
    omega

lemma octal_rowsOf_length {L : List Label} (hL : ∀ l ∈ L, l.row < 8) {j : ℕ} (hj : j < 8) :
    octal (Format.rowsOf L + j * 8 ^ L.length) L.length = j := by
  rw [octal_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (rowsOf_lt hL),
    zero_add, Nat.mod_eq_of_lt hj]

/-- The label number `i`. -/
def Group.label (g : Group) (i : ℕ) : Label := g.labels.getD i ⟨0, false, 0⟩

/-- The probability of the pattern of the group with its factor, times a function. -/
noncomputable def Group.mean (g : Group) (K : ℕ) (f : (Fin K → V) → ℝ) : ℝ :=
  G.mean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) fun y ↦
    G.indicator (edgeSet g.edges) y * G.factor g.mark y * f y

/-- The sum of the weights times the probabilities with the factor `1 / 2 - conflict mass`. -/
noncomputable def Group.value (g : Group) (K : ℕ) : ℝ :=
  ∑ x : Fin K, (g.label x).value * g.mean G K fun y ↦ 1 / 2 - G.mass (y x)

open scoped Classical in
/-- The value of the patterns with the new label in row `j`. -/
noncomputable def Group.baseValue (g : Group) (K j : ℕ) (b : Base) : ℝ :=
  G.mean (ConflictGraph.rowsFn n (K + 1) (Format.rowsOf g.labels + j * 8 ^ K)) fun y ↦
    (if G.Agree g.edges 0 y then 1 else 0) *
      (b.signed + ((if j = g.used then n - j else 1 : ℕ) : ℝ) * G.newSum j y 0 g.labels) *
        G.factor g.mark y

/-- The part of a group for the table number `s`, for the bases from row `j` on. -/
noncomputable def Group.part (g : Group) (K s : ℕ) : List Base → ℕ → ℝ
  | [], _ => 0
  | b :: l, j => (if b.sel = s then g.baseValue G K j b else 0) + g.part K s l (j + 1)

/-- The part of a list of groups for the table number `s`. -/
noncomputable def groupPart (K s : ℕ) (l : List Group) : ℝ :=
  (l.map fun g ↦ g.part G K s g.bases 0).sum

/-- The conditions tested by `Group.valid`. -/
structure Group.Valid (n K S : ℕ) (g : Group) : Prop where
  length : g.labels.length = K
  bases : g.bases.length = g.used + 1
  used : g.used < n
  row : ∀ l ∈ g.labels, l.row < g.used
  sel : ∀ b ∈ g.bases, b.sel < S
  mark : validMark K g.mark = true
  edges : EdgesValid K g.edges
  sum : positive (g.labels.map fun l ↦ (l.neg, l.weight)) +
      2 * positive (g.bases.map fun b ↦ (b.neg, b.value)) =
    negative (g.labels.map fun l ↦ (l.neg, l.weight)) +
      2 * negative (g.bases.map fun b ↦ (b.neg, b.value))

omit [NeZero n] in
lemma Group.valid_iff {S : ℕ} {g : Group} (h : g.valid n K S = true) : g.Valid n K S := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq,
    Nat.succ_eq_add_one, Nat.add_one_le_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun e he ↦ ?_, h8⟩
  obtain ⟨a, b, c⟩ := h7 e he
  change e % 6 = 0 at a
  change e / 48 < e / 6 % 8 at b
  change e / 6 % 8 < K at c
  exact ⟨e / 48, e / 6 % 8, b, c, by omega⟩

lemma run_represents (good : F.Good n K relabel) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    {S s : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true) {A A' : Table ℕ} {b : ℕ}
    {x : ℝ} (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x)
    (hA : F.run relabel R s l A = some A') :
    Represents F.bits F.window (G.keyMean (K + 1)) R A' (b + loads n l)
      (x + groupPart G K s l) := by
  induction l generalizing A b x with
  | nil =>
    obtain rfl := Option.some_inj.mp hA
    simpa [loads, groupPart] using h
  | cons g l ih =>
    obtain ⟨A₁, h1, h2⟩ := andThen_eq_some hA
    have hl : g.valid n K S = true ∧ l.all (Group.valid n K S) = true := Bool.and_eq_true_iff.mp hl
    have v := Group.valid_iff hl.1
    have hrow : ∀ l ∈ g.labels, l.row < 8 := fun l hl ↦
      (v.row l hl).trans (v.used.trans_le good.rows_le)
    -- the bases of one group
    have step (B : List Base) (j : ℕ) (hB : j + B.length = g.used + 1) {A A' : Table ℕ} {b : ℕ}
        {x : ℝ} (h : Represents F.bits F.window (G.keyMean (K + 1)) R A b x)
        (hA : F.bases relabel R s g (Format.rowsOf g.labels) B j A = some A') :
        Represents F.bits F.window (G.keyMean (K + 1)) R A' (b + g.load n B)
          (x + g.part G K s B j) := by
      induction B generalizing j A b x with
      | nil =>
        obtain rfl := Option.some_inj.mp hA
        simpa [Group.load, Group.part] using h
      | cons a B ihB =>
        obtain ⟨A₁, h1, h2⟩ := andThen_eq_some hA
        rw [List.length_cons] at hB
        have hj : j ≤ g.used := by omega
        have next : Represents F.bits F.window (G.keyMean (K + 1)) R A₁
            (b + 2 ^ g.labels.length * (a.value + n * weightSum g.labels))
            (x + if a.sel = s then g.baseValue G K j a else 0) := by
          cases hs : Nat.beq a.sel s
          · rw [hs] at h1
            obtain rfl := Option.some_inj.mp h1
            have ne : ¬ a.sel = s := fun e ↦ by rw [e, Nat.beq_refl] at hs; cases hs
            rw [ite_eq_right ne, add_zero]
            exact h.mono (Nat.le_add_right _ _)
          · rw [hs, Bool.cond_true, good.size, good.rows] at h1
            have mult : cond (Nat.beq j g.used) (Nat.sub n j) 1 =
                if j = g.used then n - j else 1 := by
              by_cases e : j = g.used
              · rw [e, Nat.beq_refl, ite_eq_left rfl, Bool.cond_true]; rfl
              · rw [Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true e), ite_eq_right e]; rfl
            rw [mult] at h1
            have hj8 : j < 8 := hj.trans_lt (v.used.trans_le good.rows_le)
            have e0 : 6 * (8 * 0 + K) = Nat.mul 6 (Nat.pred (K + 1)) := by simp
            have r := expand_represents G good loop (src := Format.rowsOf g.labels + j * 8 ^ K)
              (j := j) (o := 0) (p := cond a.neg 0 a.value) (q := cond a.neg a.value 0) (t := 0)
              v.mark (by rw [← v.length]; exact octal_rowsOf_length hrow hj8)
              (by rw [zero_add, v.length])
              (fun k hk ↦ by rw [zero_add, ← v.length]; exact octal_rowsOf hrow j hk)
              (fun e he ↦ by
                obtain ⟨i, k, h1, h2, h3⟩ := v.edges e he
                exact ⟨i, k, h1, h2.trans (Nat.lt_succ_self K), h3⟩)
              (fun i _ hi ↦ by
                obtain ⟨i', k, h1, h2, h3⟩ := v.edges _ hi
                have := good.le
                omega)
              h (by rw [e0]; exact h1)
            have signed : ((cond a.neg 0 a.value : ℕ) : ℝ) - (cond a.neg a.value 0 : ℕ) =
                a.signed := by
              unfold Base.signed; cases a.neg <;> simp
            have total : cond a.neg 0 a.value + cond a.neg a.value 0 = a.value := by
              cases a.neg <;> simp
            rw [signed, total] at r
            rw [ite_eq_left (Nat.eq_of_beq_eq_true hs)]
            refine r.mono ?_
            gcongr
            split_ifs
            · exact Nat.sub_le _ _
            · exact NeZero.one_le
        have := ihB (j + 1) (by omega) next h2
        simpa only [Group.load, Group.part, add_assoc] using this
    have := ih hl.2 (step g.bases 0 (by rw [v.bases, zero_add]) h h1) h2
    simpa only [loads, groupPart, List.map_cons, List.sum_cons, add_assoc] using this

/-! ### The sum over all tables -/

omit [NeZero n] in
lemma ConflictGraph.newSum_eq (j : ℕ) (y : Fin (K + 1) → V) (t : ℕ) (L : List Label) :
    G.newSum j y t L = ∑ i ∈ range L.length, if (L.getD i ⟨0, false, 0⟩).row = j then 0 else
      (L.getD i ⟨0, false, 0⟩).value * G.c (y (Fin.ofNat (K + 1) (t + i))) (y (Fin.last K)) := by
  induction L generalizing t with
  | nil => rfl
  | cons l L ih =>
    rw [List.length_cons, sum_range_succ', newSum, ih, add_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [List.getD_cons_succ, add_right_comm, add_assoc]

lemma positive_sub_negative (l : List (Bool × ℕ)) :
    (positive l : ℝ) - negative l = (l.map fun a ↦ if a.1 then -(a.2 : ℝ) else a.2).sum := by
  induction l with
  | nil => simp [positive, negative]
  | cons a l ih =>
    have h1 : positive (a :: l) = cond a.1 0 a.2 + positive l := rfl
    have h2 : negative (a :: l) = cond a.1 a.2 0 + negative l := rfl
    rw [h1, h2, List.map_cons, List.sum_cons, ← ih]
    cases a.1
    · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]; push_cast; ring
    · simp only [Bool.cond_true, ite_true]; push_cast; ring

open scoped Classical in
lemma Group.Valid.baseValue_eq {S : ℕ} {g : Group} (v : g.Valid n K S) (hn : n ≤ 8)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) {j : ℕ} (hj : j ≤ g.used) (b : Base) :
    g.baseValue G K j b = b.signed * g.mean G K (fun _ ↦ 1) +
      ((if j = g.used then n - j else 1 : ℕ) : ℝ) * ∑ x : Fin K, (g.label x).value *
        G.rowMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels))
          (fun y ↦ G.indicator (edgeSet g.edges) y * G.factor g.mark y) x (Fin.ofNat n j) := by
  have hrow : ∀ l ∈ g.labels, l.row < 8 := fun l hl ↦ (v.row l hl).trans (v.used.trans_le hn)
  have hget (x : Fin K) : (g.label x) = g.labels[x.val]'(by rw [v.length]; exact x.2) :=
    List.getD_eq_getElem _ _ _
  have rows : ConflictGraph.rowsFn n (K + 1) (Format.rowsOf g.labels + j * 8 ^ K) =
      ConflictGraph.extend (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) (Fin.ofNat n j) := by
    ext x
    refine Fin.lastCases ?_ (fun x ↦ ?_) x
    · rw [ConflictGraph.extend, Fin.snoc_last, ConflictGraph.rowsFn, Fin.val_last]
      have := octal_rowsOf_length hrow (j := j) (hj.trans_lt (v.used.trans_le hn))
      rw [v.length] at this
      rw [this]
    · rw [ConflictGraph.extend, Fin.snoc_castSucc, ConflictGraph.rowsFn, ConflictGraph.rowsFn,
        Fin.val_castSucc]
      have hx : x.val < g.labels.length := by rw [v.length]; exact x.2
      have h1 := octal_rowsOf hrow j hx
      have h2 := octal_rowsOf hrow 0 hx
      rw [v.length] at h1
      rw [zero_mul, add_zero] at h2
      rw [h1, h2]
  unfold Group.baseValue
  rw [rows, G.mean_extend]
  unfold Group.mean ConflictGraph.mean ConflictGraph.rowMean
  simp only [mul_one, mul_sum (s := (univ : Finset (Equiv.Perm (Fin n))))]
  rw [sum_comm (s := (univ : Finset (Fin K))), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun π _ ↦ ?_
  simp only [mul_sum (s := (univ : Finset (Fin K → V)))]
  rw [sum_comm (s := (univ : Finset (Fin K))), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ p, G.row (y p) = π (ConflictGraph.rowsFn n K (Format.rowsOf g.labels) p)
  swap
  · push Not at hy
    obtain ⟨p, hp⟩ := hy
    have : G.drawProb (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) π y = 0 :=
      prod_eq_zero (mem_univ p) (ite_eq_right hp)
    simp [this]
  have agree (a : V) : G.Agree g.edges 0 (ConflictGraph.extend y a) ↔
      ∀ i k : Fin K, i < k → (G.c (y i) (y k) = 1 ↔ edgeSet g.edges i k) := by
    constructor
    · intro h i k hik
      have := h i.castSucc k.castSucc hik (.inl k.2)
      rwa [ConflictGraph.extend, Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    · intro h i k hik hor
      have hk : k.val < K := hor.resolve_right (Nat.not_lt_zero _)
      have old {i : Fin (K + 1)} (hi : i.val < K) :
          ConflictGraph.extend y a i = y ⟨i, hi⟩ := by
        change ConflictGraph.extend y a (Fin.castSucc ⟨i, hi⟩) = _
        rw [ConflictGraph.extend, Fin.snoc_castSucc]
      have := h ⟨i, (Fin.lt_def.mp hik).trans hk⟩ ⟨k, hk⟩ hik
      rw [old hk, old ((Fin.lt_def.mp hik).trans hk)]
      exact this
  have factor (a : V) : G.factor g.mark (ConflictGraph.extend y a) = G.factor g.mark y := by
    obtain ⟨ha, hb, -⟩ := validMark_bounds v.mark
    rw [ConflictGraph.factor, G.singleFactor_extend ha, G.singleFactor_extend hb]
    rfl
  have new (a : V) (ha : G.row a = π (Fin.ofNat n j)) :
      G.newSum j (ConflictGraph.extend y a) 0 g.labels =
        ∑ x : Fin K, (g.label x).value * G.c (y x) a := by
    rw [G.newSum_eq, v.length, ← Fin.sum_univ_eq_sum_range fun i ↦
      if (g.labels.getD i ⟨0, false, 0⟩).row = j then 0 else (g.labels.getD i ⟨0, false, 0⟩).value *
        G.c (ConflictGraph.extend y a (Fin.ofNat (K + 1) (0 + i)))
          (ConflictGraph.extend y a (Fin.last K))]
    refine sum_congr rfl fun x _ ↦ ?_
    have e : Fin.ofNat (K + 1) (0 + x.val) = x.castSucc :=
      Fin.ext (by simp)
    rw [e, ConflictGraph.extend, Fin.snoc_castSucc, Fin.snoc_last]
    change (if (g.label x).row = j then 0 else (g.label x).value * G.c (y x) a) = _
    split_ifs with hx
    · rw [loop, mul_zero]
      rw [hy, ha, ConflictGraph.rowsFn]
      have hx' : x.val < g.labels.length := by rw [v.length]; exact x.2
      have := octal_rowsOf hrow 0 hx'
      rw [zero_mul, add_zero] at this
      rw [this, ← hget, hx]
    · rfl
  have ind : (if ∀ i k : Fin K, i < k → (G.c (y i) (y k) = 1 ↔ edgeSet g.edges i k) then 1 else 0 :
      ℝ) = G.indicator (edgeSet g.edges) y := rfl
  have inner : ∑ a, G.prob (π (Fin.ofNat n j)) a *
      ((if G.Agree g.edges 0 (ConflictGraph.extend y a) then 1 else 0) *
        (b.signed + ((if j = g.used then n - j else 1 : ℕ) : ℝ) *
          G.newSum j (ConflictGraph.extend y a) 0 g.labels) *
        G.factor g.mark (ConflictGraph.extend y a)) =
      ∑ a, G.prob (π (Fin.ofNat n j)) a * (G.indicator (edgeSet g.edges) y *
        (b.signed + ((if j = g.used then n - j else 1 : ℕ) : ℝ) *
          ∑ x : Fin K, (g.label x).value * G.c (y x) a) * G.factor g.mark y) := by
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : G.row a = π (Fin.ofNat n j)
    · rw [new a ha, factor, if_congr (agree a) rfl rfl, ind]
    · rw [ConflictGraph.prob, ite_eq_right ha, zero_mul, zero_mul]
  rw [inner]
  have pull : ∑ a, G.prob (π (Fin.ofNat n j)) a * ∑ x : Fin K, (g.label x).value * G.c (y x) a =
      ∑ x : Fin K, (g.label x).value * ∑ a, G.prob (π (Fin.ofNat n j)) a * G.c (y x) a := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  set m : ℝ := ((if j = g.used then n - j else 1 : ℕ) : ℝ)
  set I := G.indicator (edgeSet g.edges) y
  set f := G.factor g.mark y
  have expand : ∑ a, G.prob (π (Fin.ofNat n j)) a *
      (I * (b.signed + m * ∑ x : Fin K, (g.label x).value * G.c (y x) a) * f) =
      I * f * (b.signed + m * ∑ x : Fin K, (g.label x).value *
        ∑ a, G.prob (π (Fin.ofNat n j)) a * G.c (y x) a) := by
    have split (a : V) : G.prob (π (Fin.ofNat n j)) a *
        (I * (b.signed + m * ∑ x : Fin K, (g.label x).value * G.c (y x) a) * f) =
        I * f * b.signed * G.prob (π (Fin.ofNat n j)) a + I * f * m *
          (G.prob (π (Fin.ofNat n j)) a * ∑ x : Fin K, (g.label x).value * G.c (y x) a) := by
      ring
    rw [sum_congr rfl fun a _ ↦ split a, sum_add_distrib, ← mul_sum, ← mul_sum, G.sum_prob, pull]
    ring
  rw [expand, mul_add, mul_add]
  congr 1
  · ring
  · simp only [mul_sum (s := (univ : Finset (Fin K)))]
    exact sum_congr rfl fun _ _ ↦ by ring

lemma Group.Valid.sum_part {S : ℕ} {g : Group} (v : g.Valid n K S) (hn : n ≤ 8)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) :
    ∑ s ∈ range S, g.part G K s g.bases 0 = -g.value G K := by
  have swap (B : List Base) (hB : ∀ b ∈ B, b.sel < S) (j : ℕ) :
      ∑ s ∈ range S, g.part G K s B j =
        ∑ i ∈ range B.length, g.baseValue G K (j + i) (B.getD i ⟨0, false, 0, 0⟩) := by
    induction B generalizing j with
    | nil => simp [Group.part]
    | cons b B ih =>
      simp only [Group.part, sum_add_distrib]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hB b List.mem_cons_self)),
        ih fun b hb ↦ hB b (.tail _ hb), List.length_cons, sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, add_assoc, add_comm 1]
  have signed : ∑ i ∈ range (g.used + 1), (g.bases.getD i ⟨0, false, 0, 0⟩).signed =
      -(1 / 2) * ∑ x : Fin K, (g.label x).value := by
    have h1 := positive_sub_negative (g.labels.map fun l ↦ (l.neg, l.weight))
    have h2 := positive_sub_negative (g.bases.map fun b ↦ (b.neg, b.value))
    have h3 : ((positive (g.labels.map fun l ↦ (l.neg, l.weight)) : ℕ) : ℝ) +
        2 * (positive (g.bases.map fun b ↦ (b.neg, b.value)) : ℕ) =
        (negative (g.labels.map fun l ↦ (l.neg, l.weight)) : ℕ) +
        2 * (negative (g.bases.map fun b ↦ (b.neg, b.value)) : ℕ) := by exact_mod_cast v.sum
    have get {α : Type} (l : List α) (a : α) (f : α → ℝ) :
        ∑ i ∈ range l.length, f (l.getD i a) = (l.map f).sum := by
      induction l with
      | nil => rfl
      | cons b l ih =>
        rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
        rfl
    have e1 := get g.bases ⟨0, false, 0, 0⟩ Base.signed
    have e2 := get g.labels ⟨0, false, 0⟩ Label.value
    rw [v.bases] at e1
    rw [v.length, ← Fin.sum_univ_eq_sum_range fun i ↦ (g.labels.getD i ⟨0, false, 0⟩).value] at e2
    rw [List.map_map] at h1 h2
    change _ = (g.labels.map Label.value).sum at h1
    change _ = (g.bases.map Base.signed).sum at h2
    change _ = -(1 / 2) * ∑ x : Fin K, (g.labels.getD x ⟨0, false, 0⟩).value
    rw [e1, e2, ← h1, ← h2]
    linarith
  have hrow (p : Fin K) :
      (ConflictGraph.rowsFn n K (Format.rowsOf g.labels) p).val < g.used := by
    have hp : p.val < g.labels.length := by rw [v.length]; exact p.2
    have := octal_rowsOf (fun l hl ↦ (v.row l hl).trans (v.used.trans_le hn)) 0 hp
    rw [zero_mul, add_zero] at this
    have hlt := v.row _ (List.getElem_mem hp)
    rw [ConflictGraph.rowsFn, this]
    exact (Nat.mod_le _ _).trans_lt hlt
  rw [swap g.bases v.sel, v.bases]
  simp only [zero_add]
  rw [sum_congr rfl fun j hj ↦ v.baseValue_eq G hn loop (Nat.lt_succ_iff.mp (mem_range.mp hj)) _,
    sum_add_distrib, ← sum_mul, signed]
  simp only [mul_sum (s := (univ : Finset (Fin K)))]
  rw [sum_comm]
  unfold Group.value
  rw [sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have r := G.sum_range_rowMean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels))
    (fun y ↦ G.indicator (edgeSet g.edges) y * G.factor g.mark y) x v.used hrow
  have half : g.mean G K (fun y ↦ 1 / 2 - G.mass (y x)) = 1 / 2 * g.mean G K (fun _ ↦ 1) -
      G.mean (ConflictGraph.rowsFn n K (Format.rowsOf g.labels)) fun y ↦
        G.indicator (edgeSet g.edges) y * G.factor g.mark y * G.mass (y x) := by
    rw [eq_sub_iff_add_eq]
    unfold Group.mean
    rw [← G.mean_add, ← G.mean_mul_left]
    exact congrArg _ (funext fun y ↦ by ring)
  rw [half, ← r, sum_congr rfl fun j _ ↦ mul_left_comm _ _ _, ← mul_sum]
  ring

/-- **The groups add up to minus their values.** -/
lemma sum_groupPart {S : ℕ} {l : List Group} (hl : l.all (Group.valid n K S) = true) (hn : n ≤ 8)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) :
    ∑ s ∈ range S, groupPart G K s l = -(l.map fun g ↦ g.value G K).sum := by
  induction l with
  | nil => simp [groupPart]
  | cons g l ih =>
    have hl : g.valid n K S = true ∧ l.all (Group.valid n K S) = true := Bool.and_eq_true_iff.mp hl
    have e (s : ℕ) : groupPart G K s (g :: l) = g.part G K s g.bases 0 + groupPart G K s l := rfl
    simp only [e, sum_add_distrib]
    rw [ih hl.2, (Group.valid_iff hl.1).sum_part G hn loop, List.map_cons, List.sum_cons, neg_add]

/-- Groups without negative weights have nonnegative values. -/
lemma Group.value_nonneg {g : Group} (h : g.nonneg = true) : 0 ≤ g.value G K := by
  refine sum_nonneg fun x _ ↦ mul_nonneg ?_ <| G.mean_nonneg _ fun y ↦ mul_nonneg
    (mul_nonneg (G.indicator_nonneg _ y) (G.factor_nonneg _ y)) (sub_nonneg.mpr (G.sum_c_le _))
  unfold Group.label Label.value
  by_cases hx : x.val < g.labels.length
  · have := List.all_eq_true.mp h _ (List.getElem_mem hx)
    rw [List.getD_eq_getElem _ _ hx, ite_eq_right (by simpa using this)]
    exact Nat.cast_nonneg _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
    simp

end Run

end FewRows
