module

public import FewRows.Checker
public import FewRows.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker

* `Certificate.sum_eq_zero`: if the halves of the coefficients agree, the terms have the sum `0`.
* `Certificate.Proves`: all conditions on a certificate. They can be checked in pieces, with
  `Certificate.total_drop` and `Certificate.forall_lt_add`.
* `Certificate.Proves.le_mean`: the resulting lower bound for the probability of no conflict.
* `Certificate.Proves.mean_eq_zero`: in the case of equality all terms vanish.
-/

@[expose] public section

open Finset

namespace FewRows

lemma Certificate.allBelow_iff {k : ℕ} {f : ℕ → Bool} :
    allBelow k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih => rw [allBelow, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-- A conditional value that is present. -/
lemma cond_eq_some {b : Bool} {x s : ℕ} (h : cond b (some x) none = some s) :
    b = true ∧ x = s := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some_inj.mp h⟩

lemma not_beq {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n]

/-- The place number `p`: its row and its position in the row. -/
def place (n : ℕ) [NeZero n] (p : ℕ) : Fin n × Fin n := (Fin.ofNat n (p / n), Fin.ofNat n p)

lemma place_mul_add (a : Fin n × Fin n) : place n (n * a.1 + a.2) = a := by
  have hn : 0 < n := NeZero.pos n
  ext
  · simp [place, Nat.mul_add_div hn, Nat.div_eq_of_lt a.2.2]
  · simp [place, Nat.mod_eq_of_lt a.2.2]

lemma eq_of_place {p : ℕ} (hp : p < n * n) : n * (place n p).1 + (place n p).2 = p := by
  have : p / n < n := Nat.div_lt_of_lt_mul hp
  simp [place, Nat.mod_eq_of_lt this, Nat.div_add_mod]

lemma place_injOn {p q : ℕ} (hp : p < n * n) (hq : q < n * n) (h : place n p = place n q) :
    p = q := by
  rw [← eq_of_place hp, ← eq_of_place hq, h]

variable (G : ConflictGraph V (Fin n))

/-- The value of `c` at two places for the draw `y`. -/
noncomputable def pairValue (e : Pair) (y : Fin n × Fin n → V) : ℝ :=
  G.c (y (place n e.1)) (y (place n e.2))

/-- The product of `c` over the pairs. -/
noncomputable def pairProd (L : List Pair) (y : Fin n × Fin n → V) : ℝ :=
  (L.map fun e ↦ pairValue G e y).prod

open scoped Classical in
/-- The product of `c` over a set of pairs. -/
noncomputable def maskValue (M : ℕ) (y : Fin n × Fin n → V) : ℝ :=
  if ∀ i, M.testBit i = true → pairValue G (i / (n * n), i % (n * n)) y = 1 then 1 else 0

lemma pairValue_code {p q : ℕ} (hp : p < n * n) (hq : q < n * n) (y : Fin n × Fin n → V) :
    pairValue G (code (n * n) p q / (n * n), code (n * n) p q % (n * n)) y =
      pairValue G (p, q) y := by
  have key (a b : ℕ) (hb : b < n * n) :
      ((n * n * a + b) / (n * n), (n * n * a + b) % (n * n)) = (a, b) := by
    have h0 : 0 < n * n := (Nat.zero_le _).trans_lt hb
    rw [Nat.mul_add_div h0, Nat.div_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, add_zero]
  have : code (n * n) p q = bif Nat.ble p q then n * n * p + q else n * n * q + p := rfl
  rw [this]
  cases Nat.ble p q
  · rw [Bool.cond_false, key _ _ hp]
    exact G.c_symm _ _
  · rw [Bool.cond_true, key _ _ hq]

lemma maskValue_lor (M i : ℕ) (y : Fin n × Fin n → V) :
    maskValue G (M ||| 1 <<< i) y =
      pairValue G (i / (n * n), i % (n * n)) y * maskValue G M y := by
  let P (j : ℕ) : Prop := pairValue G (j / (n * n), j % (n * n)) y = 1
  have : (∀ j, (M ||| 1 <<< i).testBit j = true → P j) ↔
      P i ∧ ∀ j, M.testBit j = true → P j := by
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h i (.inr rfl), fun j hj ↦ h j (.inl hj)⟩,
      fun h j hj ↦ hj.elim (h.2 j) fun e ↦ e ▸ h.1⟩
  unfold maskValue
  split_ifs with h1 h2 h2
  · rw [show pairValue G (i / (n * n), i % (n * n)) y = 1 from (this.mp h1).1, one_mul]
  · exact absurd (this.mp h1).2 h2
  · have h : pairValue G (i / (n * n), i % (n * n)) y = 0 ∨ P i := G.c_eq _ _
    rw [h.resolve_right fun h ↦ h1 (this.mpr ⟨h, h2⟩), zero_mul]
  · rw [mul_zero]

namespace Certificate

variable {C : Certificate}

/-- The permutation number `j` as a permutation of the places. -/
lemma exists_perm {j : ℕ} (h : C.permValid n j = true) :
    ∃ (σ : Equiv.Perm (Fin n × Fin n)) (τ : Equiv.Perm (Fin n)), (∀ a, (σ a).1 = τ a.1) ∧
      ∀ p < n * n, digit (C.places j) p < n * n ∧
        place n (digit (C.places j) p) = σ (place n p) := by
  simp only [permValid, Bool.and_eq_true, allBelow_iff, Nat.ble_eq, Nat.beq_eq,
    Nat.succ_eq_add_one, Nat.add_one_le_iff] at h
  obtain ⟨h, h'⟩ := h
  have lt (a : Fin n × Fin n) : n * a.1 + a.2 < n * n := by
    have h1 : n * (a.1 + 1) ≤ n * n := Nat.mul_le_mul_left n a.1.2
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact (Nat.add_lt_add_left a.2.2 _).trans_le h1
  let τ (r : Fin n) : Fin n := ⟨digit (C.rows j) r, (h' r r.2).1⟩
  let σ (a : Fin n × Fin n) : Fin n × Fin n := place n (digit (C.places j) (n * a.1 + a.2))
  have hτ : Function.Injective τ := fun a b hab ↦ Fin.ext <|
    (h' a a.2).2.symm.trans ((congrArg (digit (C.rowsInv j)) (congrArg Fin.val hab)).trans
      (h' b b.2).2)
  have hσ : Function.Injective σ := fun a b hab ↦ by
    have e := congrArg (digit (C.placesInv j)) (place_injOn (h _ (lt a)).1 (h _ (lt b)).1 hab)
    rw [← place_mul_add a, ← place_mul_add b,
      (h _ (lt a)).2.1.symm.trans (e.trans (h _ (lt b)).2.1)]
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ),
    Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), fun a ↦ ?_, fun p hp ↦
    ⟨(h p hp).1, ?_⟩⟩
  · ext
    have h1 := (h _ (lt a)).2.2
    change _ / n = digit _ ((n * a.1 + a.2) / n) at h1
    rw [Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt a.2.2, add_zero] at h1
    change digit (C.places j) (n * a.1 + a.2) / n % n = digit (C.rows j) a.1
    rw [h1, Nat.mod_eq_of_lt (h' _ a.1.2).1]
  · simp only [Equiv.ofBijective_apply, σ, eq_of_place hp]

lemma maskValue_maskOf {x : ℕ} {σ : Equiv.Perm (Fin n × Fin n)}
    (hσ : ∀ p < n * n, digit x p < n * n ∧ place n (digit x p) = σ (place n p))
    {L : List Pair} (hL : ∀ e ∈ L, e.1 < n * n ∧ e.2 < n * n) (y : Fin n × Fin n → V) :
    maskValue G (maskOf (n * n) x L) y = pairProd G L (y ∘ σ) := by
  induction L with
  | nil => simp [maskValue, maskOf, pairProd]
  | cons e L ih =>
    obtain ⟨hp, hq⟩ := hL e List.mem_cons_self
    change maskValue G (_ ||| 1 <<< _) y = _
    rw [maskValue_lor, ih fun e h ↦ hL e (.tail _ h), pairValue_code G (hσ _ hp).1 (hσ _ hq).1]
    simp [pairProd, pairValue, (hσ _ hp).2, (hσ _ hq).2]

/-- The mean along the rows of the places. -/
noncomputable abbrev _root_.FewRows.ConflictGraph.placeMean (f : (Fin n × Fin n → V) → ℝ) : ℝ :=
  G.mean Prod.fst f

variable (C) in
/-- The mean of the representative for the digit `i`, with a minus sign in the second half. -/
noncomputable def digitValue (i : ℕ) : ℝ :=
  if i < C.numReps then G.placeMean (maskValue G (C.reps i))
  else -G.placeMean (maskValue G (C.reps (i - C.numReps)))

variable (C) in
/-- The collected coefficients `s` have sum at most `b` and stand for the number `x`. -/
def Represents (s b : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℕ → ℕ, s = ∑ i ∈ range (2 * C.numReps), a i * (2 ^ C.digitBits) ^ i ∧
    ∑ i ∈ range (2 * C.numReps), a i = b ∧
    x = ∑ i ∈ range (2 * C.numReps), a i * C.digitValue G i

lemma Represents.zero : C.Represents G 0 0 0 := ⟨0, by simp⟩

lemma Represents.add {s t b b' : ℕ} {x x' : ℝ} (h : C.Represents G s b x)
    (h' : C.Represents G t b' x') : C.Represents G (s + t) (b + b') (x + x') := by
  obtain ⟨a, rfl, rfl, rfl⟩ := h
  obtain ⟨a', rfl, rfl, rfl⟩ := h'
  exact ⟨a + a', by simp [add_mul, sum_add_distrib]⟩

/-- Digits of a number are unique. -/
lemma digits_unique {B : ℕ} {a a' : ℕ → ℕ} {k : ℕ} (ha : ∀ i < k, a i < B)
    (ha' : ∀ i < k, a' i < B)
    (h : ∑ i ∈ range k, a i * B ^ i = ∑ i ∈ range k, a' i * B ^ i) : ∀ i < k, a i = a' i := by
  induction k generalizing a a' with
  | zero => simp
  | succ k ih =>
    have e (f : ℕ → ℕ) : ∑ i ∈ range (k + 1), f i * B ^ i =
        B * ∑ i ∈ range k, f (i + 1) * B ^ i + f 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun i _ ↦ by ring
    rw [e, e] at h
    have h0 : a 0 = a' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (ha 0 k.succ_pos),
        Nat.mod_eq_of_lt (ha' 0 k.succ_pos)] using this
    have hB : 0 < B := (Nat.zero_le _).trans_lt (ha 0 k.succ_pos)
    have := ih (a := fun i ↦ a (i + 1)) (a' := fun i ↦ a' (i + 1))
      (fun i hi ↦ ha _ (by omega)) (fun i hi ↦ ha' _ (by omega))
      (Nat.eq_of_mul_eq_mul_left hB (by rw [h0] at h; exact Nat.add_right_cancel h))
    rintro (_ | i) hi
    exacts [h0, this i (by omega)]

lemma digits_lt {B : ℕ} {a : ℕ → ℕ} {k : ℕ} (ha : ∀ i < k, a i < B) :
    ∑ i ∈ range k, a i * B ^ i < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi ↦ ha i (by omega)
    have h2 : (a k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ (ha k (by omega))
    rw [add_mul, one_mul] at h2
    rw [sum_range_succ, pow_succ']
    linarith

/-- If the halves agree, the represented number is zero. -/
lemma Represents.eq_zero {s b : ℕ} {x : ℝ} (h : C.Represents G s b x) (hb : b < 2 ^ C.digitBits)
    (hs : s % 2 ^ (C.digitBits * C.numReps) = s / 2 ^ (C.digitBits * C.numReps)) : x = 0 := by
  obtain ⟨a, rfl, rfl, rfl⟩ := h
  have lt i (hi : i < 2 * C.numReps) : a i < 2 ^ C.digitBits :=
    (single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi)).trans_lt hb
  rw [two_mul, sum_range_add, pow_mul] at hs
  simp only [pow_add, mul_left_comm _ ((2 ^ C.digitBits) ^ C.numReps), ← mul_sum] at hs
  have h1 := digits_lt fun i (hi : i < C.numReps) ↦ lt i (by omega)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h1, zero_add] at hs
  have := digits_unique (B := 2 ^ C.digitBits) (a := a) (a' := fun i ↦ a (C.numReps + i))
    (fun i hi ↦ lt i (by omega)) (fun i hi ↦ lt (C.numReps + i) (by omega)) hs
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [mem_range] at hi
  simp [digitValue, hi, ← this i hi]

lemma leaf_represents (hC : ∀ j < C.numPerms, C.permValid n j = true) {L : List Pair}
    (hL : ∀ e ∈ L, e.1 < n * n ∧ e.2 < n * n) {neg : Bool} {mult w s : ℕ}
    (h : C.leaf n L neg mult w = some s) :
    C.Represents G s mult ((bif neg then -1 else 1) * mult * G.placeMean (pairProd G L)) := by
  obtain ⟨h1, hs⟩ := cond_eq_some h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.succ_eq_add_one,
    Nat.add_one_le_iff] at h1
  obtain ⟨hi, hj, hm⟩ := h1
  obtain ⟨σ, τ, hτ, hσ⟩ := exists_perm (hC _ hj)
  have value :
      G.placeMean (maskValue G (C.reps (Nat.mod w 4096))) = G.placeMean (pairProd G L) := by
    change _ = G.mean Prod.fst (pairProd G L)
    rw [← hm, ← G.mean_comp (ρ := Prod.fst) (ρ' := Prod.fst) σ τ hτ (pairProd G L)]
    exact congrArg _ (funext fun y ↦ maskValue_maskOf G hσ hL y)
  set i := Nat.mod w 4096
  let k := cond neg (Nat.add C.numReps i) i
  have hk : k ∈ range (2 * C.numReps) := by
    rw [mem_range]; cases neg <;> simp [k] <;> omega
  refine ⟨fun i ↦ if i = k then mult else 0, ?_, ?_, ?_⟩
  · simp only [ite_mul, zero_mul, sum_ite_eq', hk, ite_true]
    rw [← hs, ← pow_mul]
    exact Nat.shiftLeft_eq _ _
  · simp only [sum_ite_eq', hk, ite_true]
  · simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq', hk, ite_true]
    rw [← value]
    cases neg <;> simp [k, digitValue, hi]

/-- The value of a factor for the draw `y`. -/
noncomputable def factorValue (f : Factor) (y : Fin n × Fin n → V) : ℝ :=
  1 - f.1 * (f.2.map fun e ↦ G.c (y (place n e.1)) (y (place n e.2))).sum

lemma add?_eq_some {a b : Option ℕ} {s : ℕ} (h : add? a b = some s) :
    ∃ x y, a = some x ∧ b = some y ∧ s = x + y := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [add?, reduceCtorEq] at h
  exact ⟨a, b, rfl, rfl, (Option.some_inj.mp h).symm⟩

lemma expand_represents (hC : ∀ j < C.numPerms, C.permValid n j = true) {witness : ℕ}
    {F : List Factor} (hF : ∀ f ∈ F, ∀ e ∈ f.2, e.1 < n * n ∧ e.2 < n * n) {L : List Pair}
    (hL : ∀ e ∈ L, e.1 < n * n ∧ e.2 < n * n) {neg : Bool} {mult o s : ℕ}
    (h : C.expand n witness F L neg mult o = some s) :
    C.Represents G s (F.foldr (fun f s ↦ s * (f.1 * f.2.length + 1)) mult)
      ((bif neg then -1 else 1) * mult *
        G.placeMean fun y ↦ pairProd G L y * (F.map fun f ↦ factorValue G f y).prod) := by
  induction F generalizing L neg mult o s with
  | nil => simpa using C.leaf_represents G hC hL h
  | cons f F ih =>
    obtain ⟨k, es⟩ := f
    obtain ⟨a, b, ha, hb, rfl⟩ := add?_eq_some h
    replace ha := ih (fun f hf ↦ hF f (.tail _ hf)) hL ha
    have hes : ∀ e ∈ es, e.1 < n * n ∧ e.2 < n * n := hF _ List.mem_cons_self
    have step {e : Pair} (he : e.1 < n * n ∧ e.2 < n * n) {o s : ℕ}
        (h : C.expand n witness F (e :: L) (!neg) (mult * k) o = some s) :=
      ih (fun f hf ↦ hF f (.tail _ hf)) (List.forall_mem_cons.mpr ⟨he, hL⟩) h
    have foldr_mul (m : ℕ) : F.foldr (fun f s ↦ s * (f.1 * f.2.length + 1)) (mult * m) =
        F.foldr (fun f s ↦ s * (f.1 * f.2.length + 1)) mult * m := by
      clear * -
      induction F with
      | nil => rfl
      | cons f F ih => simp only [List.foldr_cons, ih]; ring
    have branch (l : List Pair) (hl : ∀ e ∈ l, e.1 < n * n ∧ e.2 < n * n) : ∀ o b,
        branches (fun e ↦ C.expand n witness F (e :: L) (!neg) (mult * k)) l o = some b →
        C.Represents G b (F.foldr (fun f s ↦ s * (f.1 * f.2.length + 1)) mult * (k * l.length))
          ((bif neg then -1 else 1) * mult * G.placeMean fun y ↦ pairProd G L y *
            ((-k * (l.map fun e ↦ G.c (y (place n e.1)) (y (place n e.2))).sum) *
              (F.map fun f ↦ factorValue G f y).prod)) := by
      induction l with
      | nil =>
        intro o b hb
        obtain rfl : 0 = b := Option.some_inj.mp hb
        convert Represents.zero (C := C) G using 1
        simp [ConflictGraph.placeMean, ConflictGraph.mean]
      | cons e l ihl =>
        intro o b hb
        obtain ⟨a, b, ha, hb', rfl⟩ := add?_eq_some hb
        convert (step (hl e List.mem_cons_self) ha).add G
          (ihl (fun e he ↦ hl e (.tail _ he)) _ _ hb') using 1
        · rw [foldr_mul, List.length_cons]; ring
        · have hs : (bif !neg then -1 else 1 : ℝ) = -(bif neg then -1 else 1) := by
            cases neg <;> simp
          rw [hs, Nat.cast_mul, ← G.mean_mul_left, ← G.mean_mul_left, ← G.mean_mul_left,
            ← G.mean_add]
          refine congrArg _ (funext fun y ↦ ?_)
          simp only [pairProd, List.map_cons, List.prod_cons, List.sum_cons, pairValue]
          ring
    convert ha.add G (branch es (hF _ List.mem_cons_self) _ _ hb) using 1
    · simp only [List.foldr_cons]; ring
    · rw [← mul_add, ← G.mean_add]
      congr 2
      ext y
      simp only [List.map_cons, List.prod_cons, factorValue]
      ring

/-- The mean of the product of all factors of a term. -/
noncomputable def _root_.FewRows.Term.mean (t : Term) : ℝ :=
  G.placeMean fun y ↦ pairProd G t.base y * (t.factors.map fun f ↦ factorValue G f y).prod

/-- **Soundness of the checker.** -/
theorem sum_eq_zero (hC : ∀ j < C.numPerms, C.permValid n j = true) {l : List Term}
    (hl : ∀ t ∈ l, placesValid n t = true) (hsize : size l < 2 ^ C.digitBits) {s : ℕ}
    (hs : C.total n l = some s)
    (h : s % 2 ^ (C.digitBits * C.numReps) = s / 2 ^ (C.digitBits * C.numReps)) :
    (l.map fun t ↦ (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G).sum = 0 := by
  refine Represents.eq_zero (C := C) (s := s) G ?_ hsize h
  clear h hsize
  induction l generalizing s with
  | nil =>
    obtain rfl : 0 = s := Option.some_inj.mp hs
    exact Represents.zero G
  | cons t l ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := add?_eq_some hs
    have ht := hl t List.mem_cons_self
    simp only [placesValid, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq,
      Nat.succ_eq_add_one, Nat.add_one_le_iff] at ht
    exact (C.expand_represents G hC ht.2 ht.1 ha).add G
      (ih (fun t ht ↦ hl t (.tail _ ht)) hb)

omit [NeZero n] in
/-- Check the terms from number `a` on: first `b` terms, then the others. -/
lemma total_drop {l : List Term} {a b s s' : ℕ} (h : C.total n ((l.drop a).take b) = some s)
    (h' : C.total n (l.drop (a + b)) = some s') : C.total n (l.drop a) = some (s + s') := by
  rw [← List.drop_drop] at h'
  rw [← List.take_append_drop b (l.drop a)]
  generalize (l.drop a).take b = l₁, (l.drop a).drop b = l₂ at h h'
  induction l₁ generalizing s with
  | nil =>
    obtain rfl : 0 = s := Option.some_inj.mp h
    rw [List.nil_append, h', Nat.zero_add]
  | cons t l₁ ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := add?_eq_some h
    change add? _ (C.total n (l₁ ++ l₂)) = _
    rw [hx, ih hy, Nat.add_assoc]
    rfl

/-- Check all numbers below `a`, then `b` more. -/
lemma forall_lt_add {f : ℕ → Bool} {a b : ℕ} (h : ∀ j < a, f j = true)
    (h' : allBelow b (fun j ↦ f (a + j)) = true) : ∀ j < a + b, f j = true := by
  intro j hj
  rcases Nat.lt_or_ge j a with hja | hja
  · exact h j hja
  · have := allBelow_iff.mp h' (j - a) (by omega)
    rwa [Nat.add_sub_cancel' hja] at this

omit [Fintype V] in
lemma update_ne {y : Fin n × Fin n → V} {p z : ℕ} (hp : p < n * n) (hz : z < n * n) (h : p ≠ z)
    (v : V) : Function.update y (place n z) v (place n p) = y (place n p) :=
  Function.update_of_ne (fun e ↦ h (place_injOn hp hz e)) _ _

omit [NeZero n] in
lemma slackPlacesValid_iff {S : List (ℕ × List ℕ)} : slackPlacesValid n S = true ↔
    ∀ s ∈ S, s.1 < n * n ∧ ∀ z ∈ s.2, z < n * n := by
  simp only [slackPlacesValid, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.succ_eq_add_one, Nat.add_one_le_iff]

lemma slacksValid_place {base : List Pair} {singles : List Pair} {S : List (ℕ × List ℕ)}
    (hp : ∀ s ∈ S, s.1 < n * n ∧ ∀ z ∈ s.2, z < n * n)
    (h : slacksValid n base singles S = true) :
    ConflictGraph.SlacksValid Prod.fst
      (S.map fun s ↦ ((place n s.1, s.2.map (place n)) : ConflictGraph.Slack _)) := by
  induction S with
  | nil => trivial
  | cons s S ih =>
    simp only [slacksValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, not_beq] at h
    obtain ⟨nodup, hxz, -, sep, h⟩ := h
    obtain ⟨hx, hz⟩ := hp s List.mem_cons_self
    have hS := fun t ht ↦ hp t (.tail _ ht)
    refine ⟨?_, ?_, ?_, ih hS h⟩
    · change ((s.2.map (place n)).map Prod.fst).Nodup
      rw [List.map_map]
      refine List.Nodup.map_on (fun a ha b hb e ↦ List.inj_on_of_nodup_map nodup ha hb ?_)
        (.of_map _ nodup)
      have := congrArg Fin.val e
      change a / n % n = b / n % n at this
      rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hz a ha)),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hz b hb))] at this
    · intro hmem
      obtain ⟨z, hz', e⟩ := List.mem_map.mp hmem
      exact hxz z hz' (place_injOn (hz z hz') hx e).symm
    · intro t' ht'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      refine ⟨fun hmem ↦ ?_, fun z' hz' ↦ ?_⟩
      · obtain ⟨u, hu, e⟩ := List.mem_map.mp hmem
        exact (sep t ht).1 u hu (place_injOn ((hS t ht).2 u hu) hx e).symm
      · obtain ⟨z, hzs, rfl⟩ := List.mem_map.mp hz'
        refine ⟨fun e ↦ ((sep t ht).2 z hzs).1 (place_injOn (hz z hzs) (hS t ht).1 e),
          fun hmem ↦ ?_⟩
        obtain ⟨u, hu, e⟩ := List.mem_map.mp hmem
        exact ((sep t ht).2 z hzs).2 u hu (place_injOn ((hS t ht).2 u hu) (hz z hzs) e).symm

omit [NeZero n] in
lemma fresh_of_slacksValid {base : List Pair} {singles : List Pair}
    {S : List (ℕ × List ℕ)} (h : slacksValid n base singles S = true) :
    ∀ s ∈ S, ∀ z ∈ s.2, (∀ e ∈ base, e.1 ≠ z ∧ e.2 ≠ z) ∧ ∀ e ∈ singles, e.1 ≠ z ∧ e.2 ≠ z := by
  induction S with
  | nil => simp
  | cons s S ih =>
    simp only [slacksValid, Bool.and_eq_true, List.all_eq_true, not_beq] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    exacts [h.2.2.1, ih h.2.2.2.2 t ht]

lemma mean_nonneg {t : Term} (hp : placesValid n t = true) (h : termValid n t = true) :
    0 ≤ t.mean G := by
  simp only [termValid, Bool.and_eq_true] at h
  obtain ⟨-, hS, h⟩ := h
  rw [slackPlacesValid_iff] at hS
  simp only [placesValid, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq,
    Nat.succ_eq_add_one, Nat.add_one_le_iff] at hp
  have singles_lt : ∀ e ∈ t.singles, e.1 < n * n ∧ e.2 < n * n := fun e he ↦
    hp.2 (1, [e]) (List.mem_append_left _ (List.mem_map_of_mem he)) e List.mem_cons_self
  have fresh := fresh_of_slacksValid h
  have hc (u v : V) : 0 ≤ 1 - G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]
  have key := G.mean_slack_nonneg Prod.fst (slacksValid_place hS h)
    (f := fun y ↦ pairProd G t.base y *
      (t.singles.map fun e ↦ 1 - G.c (y (place n e.1)) (y (place n e.2))).prod)
    (fun y ↦ mul_nonneg
      (List.prod_nonneg fun a ha ↦ by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
        rcases G.c_eq (y (place n e.1)) (y (place n e.2)) with h | h <;>
          simp only [pairValue, h] <;> norm_num)
      (List.prod_nonneg fun a ha ↦ by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
        exact hc _ _))
    (by
      intro s' hs' z' hz' y v
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      have hz' : z < n * n := (hS s hs).2 z hz
      obtain ⟨f1, f2⟩ := fresh s hs z hz
      congr 1
      · unfold pairProd
        congr 1
        refine List.map_congr_left fun l hl ↦ ?_
        unfold pairValue
        rw [update_ne (hp.1 l hl).1 hz' (f1 l hl).1, update_ne (hp.1 l hl).2 hz' (f1 l hl).2]
      · congr 1
        refine List.map_congr_left fun e he ↦ ?_
        rw [update_ne (singles_lt e he).1 hz' (f2 e he).1,
          update_ne (singles_lt e he).2 hz' (f2 e he).2])
  refine key.trans_eq (congrArg G.placeMean (funext fun y ↦ ?_))
  rw [mul_assoc, Term.factors, List.map_append, List.prod_append]
  simp only [List.map_map]
  congr 3
  · refine List.map_congr_left fun e _ ↦ ?_
    simp [factorValue]
  · refine List.map_congr_left fun s _ ↦ ?_
    simp [factorValue, ConflictGraph.slackValue, Function.comp_def]

lemma value_nonneg {t : Term} (hp : placesValid n t = true) (h : termValid n t = true) :
    0 ≤ (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G := by
  have pos : t.neg = false := by
    simp only [termValid, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1
  have := mean_nonneg G hp h
  rw [pos, Bool.cond_false, one_mul]
  positivity

/-- The probability of no conflict between the first places of the rows, times `n!`. -/
noncomputable def goalMean : ℝ :=
  G.placeMean fun y ↦ ((pairs n).map fun e ↦ 1 - G.c (y (place n e.1)) (y (place n e.2))).prod

lemma sum_splitTerms (D : ℕ) (rest : List Pair) (w : ℕ → ℕ) (l base : List Pair) (neg : Bool)
    (o : ℕ) :
    ((splitTerms D rest w l base neg o).map fun t ↦
        (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G).sum =
      (bif neg then -1 else 1 : ℝ) * D * G.placeMean fun y ↦ pairProd G base y *
        ((l ++ rest).map fun e ↦ 1 - pairValue G e y).prod := by
  induction l generalizing base neg o with
  | nil =>
    simp only [splitTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.nil_append]
    unfold Term.mean
    refine congrArg _ (congrArg G.placeMean (funext fun y ↦ ?_))
    simp [Term.factors, factorValue, pairValue, Function.comp_def]
  | cons e l ih =>
    have hs : (bif !neg then -1 else 1 : ℝ) = -(bif neg then -1 else 1) := by cases neg <;> simp
    rw [splitTerms, List.map_append, List.sum_append, ih, ih, hs, ← G.mean_mul_left,
      ← G.mean_mul_left, ← G.mean_mul_left, ← G.mean_add]
    refine congrArg G.placeMean (funext fun y ↦ ?_)
    simp only [List.cons_append, List.map_cons, List.prod_cons, pairProd]
    ring

lemma mean_const (g w : ℕ) :
    Term.mean G ⟨false, g, [], [], [], w⟩ = G.placeMean fun _ ↦ 1 := by
  unfold Term.mean
  refine congrArg G.placeMean (funext fun y ↦ ?_)
  simp [Term.factors, pairProd]

/-- The certificate `C` with the terms `l` proves the bound `g / D = 2 / 2 ^ n` for `n` rows. -/
structure Proves (C : Certificate) (n D g k : ℕ) (w : ℕ → ℕ) (w' : ℕ) (l : List Term) (s : ℕ) :
    Prop where
  pos : 1 ≤ D
  ratio : g * 2 ^ n = 2 * D
  perms : ∀ j < C.numPerms, C.permValid n j = true
  terms : l.all (termValid n) = true
  places : (allTerms n D g k w w' l).all (placesValid n) = true
  size_lt : size (allTerms n D g k w w' l) < 2 ^ C.digitBits
  total_eq : C.total n (allTerms n D g k w w' l) = some s
  halves : s % 2 ^ (C.digitBits * C.numReps) = s / 2 ^ (C.digitBits * C.numReps)

namespace Proves

variable {C : Certificate} {D g k w' s : ℕ} {w : ℕ → ℕ} {l : List Term}

lemma value_nonneg (h : C.Proves n D g k w w' l s) {t : Term} (ht : t ∈ l) :
    0 ≤ (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G :=
  Certificate.value_nonneg G
    (List.all_eq_true.mp h.places t (List.mem_append_right _ (.tail _ ht)))
    (List.all_eq_true.mp h.terms t ht)

/-- The probability of no conflict is `2 / 2 ^ n` plus the terms of the certificate. -/
theorem mean_eq (h : C.Proves n D g k w w' l s) :
    D * goalMean G = D * (2 / 2 ^ n * G.placeMean fun _ ↦ 1) +
      (l.map fun t ↦ (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G).sum := by
  have sum := Certificate.sum_eq_zero G h.perms (List.all_eq_true.mp h.places) h.size_lt
    h.total_eq h.halves
  rw [allTerms, List.map_append, List.sum_append, sum_splitTerms, List.take_append_drop,
    List.map_cons, List.sum_cons, mean_const, Bool.cond_true, Bool.cond_false] at sum
  have goal : (G.placeMean fun y ↦ pairProd G [] y *
      ((pairs n).map fun e ↦ 1 - pairValue G e y).prod) = goalMean G :=
    congrArg G.placeMean (funext fun y ↦ by simp [pairProd, pairValue])
  rw [goal] at sum
  have hg : (g : ℝ) * 2 ^ n = 2 * D := by exact_mod_cast h.ratio
  have e : (D : ℝ) * (2 / 2 ^ n) = g := by
    rw [mul_div_assoc', div_eq_iff (by positivity), hg, mul_comm]
  rw [← mul_assoc, e]
  linear_combination -sum

theorem le_mean (h : C.Proves n D g k w w' l s) :
    2 / 2 ^ n * G.placeMean (fun _ ↦ 1) ≤ goalMean G := by
  have hD : (0 : ℝ) < D := by exact_mod_cast h.pos
  refine le_of_mul_le_mul_left ?_ hD
  rw [h.mean_eq G]
  refine le_add_of_nonneg_right (List.sum_nonneg fun a ha ↦ ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact h.value_nonneg G ht

/-- In the case of equality all terms of the certificate vanish. -/
theorem mean_eq_zero (h : C.Proves n D g k w w' l s)
    (eq : goalMean G = 2 / 2 ^ n * G.placeMean fun _ ↦ 1) {t : Term} (ht : t ∈ l)
    (hm : 0 < t.mult) : t.mean G = 0 := by
  have sum := h.mean_eq G
  rw [eq, left_eq_add] at sum
  have key := List.single_le_sum (fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact h.value_nonneg G ht) _ (List.mem_map_of_mem
      (f := fun t ↦ (bif t.neg then -1 else 1 : ℝ) * t.mult * t.mean G) ht)
  rw [sum] at key
  have hm' : (0 : ℝ) < t.mult := by exact_mod_cast hm
  refine (mul_eq_zero.mp (le_antisymm key (h.value_nonneg G ht))).resolve_left ?_
  cases t.neg <;> simp [hm'.ne']

end Proves

end Certificate

end FewRows
