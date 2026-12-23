module

public import ClearSets.FourRows.Checker
public import ClearSets.FourRows.Draw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker

* `eval`: the value of a polynomial for labels in all places.
* `mean_withSlack`: the mean of a term.
* `IsMean.eval_eq_zero`: a polynomial that cancels has the mean zero.
* `mean_goal_nonneg`: a certified goal has a nonnegative mean.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

/-! ### Values -/

/-- The value of a polynomial in `t`. -/
noncomputable def Coeff.eval (t : ℝ) : Coeff → ℝ
  | [] => 0
  | x :: a => x + t * eval t a

namespace Coeff

variable (t : ℝ)

lemma eval_add (a b : Coeff) : (add a b).eval t = a.eval t + b.eval t := by
  induction a generalizing b with
  | nil => simp [add, eval]
  | cons x a ih =>
    cases b with
    | nil => simp [add, eval]
    | cons y b => simp only [add, eval, ih, Int.cast_add]; ring

lemma eval_smul (k : ℤ) (a : Coeff) : (smul k a).eval t = k * a.eval t := by
  induction a with
  | nil => simp [smul, eval]
  | cons x a ih =>
    simp only [smul, List.map_cons, eval, Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma eval_mul (a b : Coeff) : (mul a b).eval t = a.eval t * b.eval t := by
  induction a with
  | nil => simp [mul, eval]
  | cons x a ih => simp only [mul, eval_add, eval_smul, eval, ih, Int.cast_zero]; ring

lemma eval_falling (n : Size) (m : ℕ) (a : Coeff) :
    (falling n m a).eval t = (∏ r ∈ range m, (n.n₀ + n.d * t - r)) * a.eval t := by
  induction m generalizing a with
  | zero => simp [falling]
  | succ m ih =>
    rw [falling, ih, eval_mul, prod_range_succ]
    simp only [Size.minus, eval]
    push_cast
    ring

lemma eval_singleton (k : ℤ) : eval t [k] = k := by simp [eval]

lemma eval_eq_zero {a : Coeff} (h : ∀ x ∈ a, x = 0) : a.eval t = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [eval, ih fun x hx ↦ h x (.tail _ hx), h x List.mem_cons_self]
    simp

lemma eval_nonneg {t : ℝ} (ht : 0 ≤ t) (a : List ℕ) : 0 ≤ eval t (a.map Int.ofNat) := by
  induction a with
  | nil => simp [eval]
  | cons x a ih => exact add_nonneg (by simp) (mul_nonneg ht ih)

end Coeff

variable {I V : Type*} [Fintype V] (S : System I V) {K : ℕ} [NeZero K] (t : ℝ)

/-- The place with the number `p`. -/
def place (p : ℕ) : Place K := (Fin.ofNat 6 (p / 9), Fin.ofNat K (rowOf p))

lemma place_placeAt {k r : ℕ} (hk : k < 6) (hr : r < K) (hK : K ≤ 9) :
    place (placeAt k r) = ((⟨k, hk⟩, ⟨r, hr⟩) : Place K) := by
  have h1 : placeAt k r = 9 * k + r := rfl
  have h2 : rowOf (placeAt k r) = r := by
    change (9 * k + r) % 9 = r
    omega
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [place, Fin.val_ofNat, h1]
    omega
  · simp only [place, Fin.val_ofNat, h2, Nat.mod_eq_of_lt hr]

lemma placeAt_div {p : ℕ} : placeAt (p / 9) (rowOf p) = p := Nat.div_add_mod p 9

/-- The product of the conflict indicators of the pairs. -/
def pairProd (L : List Pair) (y : Place K → V) : ℝ :=
  (L.map fun e ↦ S.c (y (place e.1)) (y (place e.2))).prod

/-- The value of a polynomial for the labels `y`. -/
noncomputable def eval (p : Poly) (y : Place K → V) : ℝ :=
  (p.map fun s ↦ s.1.eval t * pairProd S s.2 y).sum

namespace System

lemma c_nonneg (u v : V) : 0 ≤ S.c u v := by rcases S.c_eq u v with h | h <;> simp [h]

lemma c_le_one (u v : V) : S.c u v ≤ 1 := by rcases S.c_eq u v with h | h <;> simp [h]

end System

section Eval

variable (y : Place K → V)

lemma eval_nil : eval S t [] y = 0 := by simp [eval]

lemma eval_append (p q : Poly) : eval S t (p ++ q) y = eval S t p y + eval S t q y := by
  simp [eval]

lemma eval_smul (a : Coeff) (p : Poly) :
    eval S t (Poly.smul a p) y = a.eval t * eval S t p y := by
  induction p with
  | nil => simp [eval, Poly.smul]
  | cons s p ih =>
    simp only [eval, Poly.smul, List.map_cons, List.sum_cons, Coeff.eval_mul] at ih ⊢
    rw [ih]; ring

lemma eval_times (e : Pair) (p : Poly) :
    eval S t (Poly.times e p) y = S.c (y (place e.1)) (y (place e.2)) * eval S t p y := by
  induction p with
  | nil => simp [eval, Poly.times]
  | cons s p ih =>
    simp only [eval, Poly.times, pairProd, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

lemma eval_const (a : Coeff) : eval S t [(a, [])] y = a.eval t := by simp [eval, pairProd]

lemma eval_flatMap {ι : Type*} (l : List ι) (f : ι → Poly) :
    eval S t (l.flatMap f) y = (l.map fun i ↦ eval S t (f i) y).sum := by
  induction l with
  | nil => simp [eval]
  | cons i l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

lemma eval_pattern_nonneg (s : Term) : 0 ≤ eval S t s.pattern y := by
  unfold Term.pattern
  induction s.none with
  | nil =>
    simp only [List.foldr_nil, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Coeff.eval_singleton, Int.cast_one, one_mul, add_zero]
    refine List.prod_nonneg fun a ha ↦ ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact S.c_nonneg _ _
  | cons e l ih =>
    rw [List.foldr_cons, Poly.avoid, eval_append, eval_smul, eval_times, Coeff.eval_singleton]
    have := mul_nonneg (sub_nonneg.mpr (S.c_le_one (y (place e.1)) (y (place e.2)))) ih
    push_cast
    linarith

end Eval

lemma sum_map_range' (f : ℕ → ℝ) (r : ℕ) :
    ((List.range' 0 r).map f).sum = ∑ b ∈ range r, f b := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range'_concat, ih, sum_range_succ]

omit [NeZero K] in
lemma sum_names {r : ℕ} (hr : r ≤ K) (g : ℕ → ℝ) :
    ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r), g b = ∑ b ∈ range r, g b := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun b ↦ if b < r then g b else 0), ← sum_filter]
  congr 1
  ext b
  simp only [mem_filter, mem_range]
  omega

/-! ### Conflicts with one label from each other row -/

/-- The number of rows. -/
def Size.Fits [Fintype I] (_ : System I V) (K : ℕ) (t : ℝ) (n : Size) : Prop :=
  (Fintype.card I : ℝ) = n.n₀ + n.d * t ∧ n.names = K ∧ K ≤ 9

variable {S t} {n : Size}

omit [NeZero K] in
lemma Size.Fits.room [Fintype I] (hn : n.Fits S K t) {r : ℕ} (h : n.room r = true) :
    r < K ∨ r = K ∧ Fintype.card I = K := by
  obtain ⟨hc, rfl, -⟩ := hn
  simp only [Size.room, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  refine h.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_⟩
  rw [h3, Nat.cast_zero, zero_mul, add_zero, h2] at hc
  exact_mod_cast hc

/-- The value of `Poly.joins`. -/
lemma eval_joins [Fintype I] (hn : n.Fits S K t) {r k a : ℕ} (hr : r ≤ K) (hk : k < 6)
    (ha : rowOf a < r) (p : Poly) (y : Place K → V) :
    eval S t (Poly.joins n r k a p) y =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ (place a : Place K).2),
        eval S t p y * S.c (y (place a)) (y (⟨k, hk⟩, b)) +
      (Fintype.card I - r) * if h : r < K then
        eval S t p y * S.c (y (place a)) (y (⟨k, hk⟩, ⟨r, h⟩)) else 0 := by
  obtain ⟨hc, rfl, hK⟩ := hn
  rw [Poly.joins, eval_append, eval_flatMap, sum_map_range', ← sum_names hr, ← filter_filter,
    sum_filter _ (s := univ.filter _)]
  congr 1
  · refine sum_congr rfl fun b _ ↦ ?_
    have e : b ≠ (place a : Place n.names).2 ↔ Nat.beq b (rowOf a) = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq, ne_eq, Fin.ext_iff]
      simp only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (ha.trans_le hr)]
    cases hb : Nat.beq b (rowOf a)
    · rw [ite_eq_left (e.mpr hb), Bool.cond_false, eval_times, place_placeAt hk b.2 hK, mul_comm]
    · rw [ite_eq_right (by rw [e, hb]; simp), Bool.cond_true, eval_nil]
  · by_cases h : r < n.names
    · have h' : Nat.blt r n.names = true := by rwa [Nat.blt_eq]
      rw [dite_eq_left h, h', Bool.cond_true, eval_smul, eval_times, place_placeAt hk h hK, hc]
      simp only [Size.minus, Coeff.eval]
      push_cast
      ring
    · have h' : Nat.blt r n.names = false := by rwa [← Bool.not_eq_true, Nat.blt_eq]
      rw [dite_eq_right h, h', Bool.cond_false, eval_nil, mul_zero]

/-- A polynomial with few places depends on few labels. -/
lemma eval_congr {r k : ℕ} {p : Poly} (hp : p.low r k = true) {y y' : Place K → V}
    (h : ∀ q : ℕ, rowOf q < r → q < 9 * k → y (place q) = y' (place q)) :
    eval S t p y = eval S t p y' := by
  simp only [Poly.low, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hp
  unfold eval pairProd
  refine congrArg _ (List.map_congr_left fun s hs ↦ congrArg _ (congrArg _
    (List.map_congr_left fun e he ↦ ?_)))
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp s hs e he
  rw [h _ h1 h2, h _ h3 h4]

/-! ### The terms -/

variable [Fintype I] [DecidableEq I]

variable (S) in
/-- The product of the numbers `1 - 2 * m` for the labels in a list of places. -/
def slackProd (l : List ℕ) (f : Fin K ↪ I) (y : Place K → V) : ℝ :=
  (l.map fun b ↦ 1 - 2 * S.mass (f (place b).2) (y (place b))).prod

/-- The mean of a term. -/
lemma mean_withSlack (hn : n.Fits S K t) {l : List ℕ} {r k : ℕ} {p : Poly}
    (h : Term.slackValid n l r k p = true) :
    S.mean (fun f (y : Place K → V) ↦ eval S t p y * slackProd S l f y) =
      S.mean fun _ (y : Place K → V) ↦ eval S t (Term.withSlack n l r k p) y := by
  induction l generalizing r k p with
  | nil => simp [slackProd, Term.withSlack]
  | cons a l ih =>
    simp only [Term.slackValid, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hp, hroom, hk⟩, hl, h⟩ := h
    rw [Term.withSlack, ← ih h]
    obtain ⟨hc, rfl, hK⟩ := id hn
    have hr := hn.room hroom
    have hr' : r ≤ n.names := hr.elim le_of_lt fun h ↦ h.1.le
    have row {b : ℕ} (hb : rowOf b < r) : ((place b : Place n.names).2 : ℕ) = rowOf b := by
      simp only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hb.trans_le hr')]
    have copy {b : ℕ} (hb : b < 9 * k) : (place b : Place n.names).1 ≠ ⟨k, hk⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only [place, Fin.val_ofNat] at this
      omega
    obtain ⟨ha, hak⟩ := hl a List.mem_cons_self
    have key := S.mean_mass hr (k := ⟨k, hk⟩) (a := (place a : Place n.names))
      (by rwa [row ha]) (copy hak)
      (F := fun f (y : Place n.names → V) ↦ eval S t p y * slackProd S l f y)
      fun f f' y y' hf hy ↦ by
        have e {b : ℕ} (hb : rowOf b < r) (hb' : b < 9 * k) : y (place b) = y' (place b) :=
          hy _ (by rwa [row hb]) (copy hb')
        rw [eval_congr hp fun q ↦ e]
        unfold slackProd
        refine congrArg _ (congrArg _ (List.map_congr_left fun b hb ↦ ?_))
        obtain ⟨h1, h2⟩ := hl b (.tail _ hb)
        rw [e h1 h2, hf _ (by rwa [row h1])]
    have joined : S.mean (fun f (y : Place n.names → V) ↦
        eval S t p y * slackProd S l f y * S.mass (f (place a).2) (y (place a))) =
        S.mean fun f (y : Place n.names → V) ↦
          eval S t (Poly.joins n r k a p) y * slackProd S l f y := by
      rw [key]
      have e (f : Fin n.names ↪ I) (y : Place n.names → V) :=
        congrArg (· * slackProd S l f y) (eval_joins hn hr' hk ha p y)
      simp only [e, add_mul, sum_mul, S.mean_add, S.mean_sum]
      congr 1
      · exact sum_congr rfl fun b _ ↦ congrArg _ (funext fun f ↦ funext fun y ↦ by ring)
      · split_ifs
        · rw [← S.mean_mul_left]
          exact congrArg _ (funext fun f ↦ funext fun y ↦ by ring)
        · simp [System.mean, System.label, expect]
    have e1 (f : Fin n.names ↪ I) (y : Place n.names → V) :
        eval S t p y * slackProd S (a :: l) f y = eval S t p y * slackProd S l f y +
          -2 * (eval S t p y * slackProd S l f y * S.mass (f (place a).2) (y (place a))) := by
      simp only [slackProd, List.map_cons, List.prod_cons]
      ring
    have e2 (f : Fin n.names ↪ I) (y : Place n.names → V) :
        eval S t (Poly.slack n r k a p) y * slackProd S l f y = eval S t p y * slackProd S l f y +
          -2 * (eval S t (Poly.joins n r k a p) y * slackProd S l f y) := by
      rw [Poly.slack, eval_append, eval_smul, Coeff.eval_singleton]
      push_cast
      ring
    simp only [e1, e2, S.mean_add, S.mean_mul_left, joined]

variable (S) in
/-- The conflict mass of each label of positive weight is at most `1 / 2`. -/
def Half : Prop := ∀ i u, S.prob i u ≠ 0 → S.mass i u ≤ 1 / 2

/-- **The terms are nonnegative.** -/
lemma mean_term_nonneg (hn : n.Fits S K t) (hI : K ≤ Fintype.card I) (ht : 0 ≤ t)
    (half : Half S) {s : Term}
    (h : s.valid n = true) : 0 ≤ S.mean fun _ (y : Place K → V) ↦ eval S t (s.poly n) y := by
  simp only [Term.valid, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hr, h⟩ := h
  simp only [Term.poly, eval_smul, S.mean_mul_left]
  refine mul_nonneg ?_ ?_
  · rw [Coeff.eval_falling, ← hn.1]
    refine mul_nonneg (prod_nonneg fun r h ↦ ?_) (Coeff.eval_nonneg ht _)
    have h1 : r ≤ Fintype.card I := by
      have := mem_range.mp h
      have := hn.2.1
      omega
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  rw [← mean_withSlack hn h]
  refine sum_nonneg fun f _ ↦ sum_nonneg fun y _ ↦ ?_
  by_cases h0 : ∏ q : Place K, S.prob (f q.2) (y q) = 0
  · rw [h0, zero_mul]
  refine mul_nonneg (prod_nonneg fun _ _ ↦ S.prob_nonneg _ _)
    (mul_nonneg (eval_pattern_nonneg S t y s) (List.prod_nonneg fun x hx ↦ ?_))
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  linarith [half _ _ (prod_ne_zero_iff.mp h0 (place b) (mem_univ _))]

/-! ### Comparison of coefficients -/

open scoped Classical in
variable (S) in
/-- The product of the conflict indicators over a set of pairs. -/
noncomputable def maskValue (M : ℕ) (y : Place K → V) : ℝ :=
  if ∀ i, M.testBit i = true → S.c (y (place (i / 54))) (y (place (i % 54))) = 1 then 1 else 0

omit [Fintype I] [DecidableEq I] in
lemma c_code {p q : ℕ} (hp : p < 54) (hq : q < 54) (y : Place K → V) :
    S.c (y (place (code p q / 54))) (y (place (code p q % 54))) =
      S.c (y (place p)) (y (place q)) := by
  have : code p q = bif Nat.ble p q then 54 * p + q else 54 * q + p := rfl
  rw [this]
  cases Nat.ble p q
  · rw [Bool.cond_false, show (54 * q + p) / 54 = q by omega, show (54 * q + p) % 54 = p by omega]
    exact S.c_symm _ _
  · rw [Bool.cond_true, show (54 * p + q) / 54 = p by omega, show (54 * p + q) % 54 = q by omega]

omit [Fintype I] [DecidableEq I] in
lemma maskValue_lor (M i : ℕ) (y : Place K → V) : maskValue S (M ||| 1 <<< i) y =
    S.c (y (place (i / 54))) (y (place (i % 54))) * maskValue S M y := by
  let P (j : ℕ) : Prop := S.c (y (place (j / 54))) (y (place (j % 54))) = 1
  have : (∀ j, (M ||| 1 <<< i).testBit j = true → P j) ↔
      P i ∧ ∀ j, M.testBit j = true → P j := by
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h i (.inr rfl), fun j hj ↦ h j (.inl hj)⟩,
      fun h j hj ↦ hj.elim (h.2 j) fun e ↦ e ▸ h.1⟩
  unfold maskValue
  split_ifs with h1 h2 h2
  · rw [show S.c (y (place (i / 54))) (y (place (i % 54))) = 1 from (this.mp h1).1, one_mul]
  · exact absurd (this.mp h1).2 h2
  · have h : S.c (y (place (i / 54))) (y (place (i % 54))) = 0 ∨ P i := S.c_eq _ _
    rw [h.resolve_right fun h ↦ h1 (this.mpr ⟨h, h2⟩), zero_mul]
  · rw [mul_zero]

lemma allBelow_iff {k : ℕ} {f : ℕ → Bool} : allBelow k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih => rw [allBelow, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

omit [NeZero K] in
lemma isPlace_iff {p : ℕ} : isPlace K p = true ↔ p < 54 ∧ rowOf p < K := by
  simp only [isPlace, Bool.and_eq_true, Nat.blt_eq]

lemma placeAt_of_isPlace {p : ℕ} (hK : K ≤ 9) (h : isPlace K p = true) :
    placeAt (place p : Place K).1 (place p : Place K).2 = p := by
  obtain ⟨h1, h2⟩ := isPlace_iff.mp h
  have := place_placeAt (K := K) (k := p / 9) (by omega) h2 hK
  rw [placeAt_div] at this
  rw [this]
  exact placeAt_div

/-- A valid pair of numbers is a permutation of the places. -/
lemma exists_perm (hK : K ≤ 9) {x : ℕ × ℕ} (h : permValid K x = true) :
    ∃ (σ : Equiv.Perm (Place K)) (τ : Equiv.Perm (Fin K)), (∀ a, (σ a).2 = τ a.2) ∧
      ∀ p, isPlace K p = true → digit x.1 p < 54 ∧ place (digit x.1 p) = σ (place p) := by
  simp only [permValid, allBelow_iff, Bool.and_eq_true, Nat.beq_eq] at h
  let σ (a : Place K) : Place K := place (digit x.1 (placeAt a.1 a.2))
  let τ (r : Fin K) : Fin K := (σ (0, r)).2
  have back (a : Place K) : place (placeAt a.1 a.2) = a := place_placeAt a.1.2 a.2.2 hK
  have hσ : Function.Injective σ := fun a b hab ↦ by
    obtain ⟨a1, a2, -⟩ := h a.1 a.1.2 a.2 a.2.2
    obtain ⟨b1, b2, -⟩ := h b.1 b.1.2 b.2 b.2.2
    have e : digit x.1 (placeAt a.1 a.2) = digit x.1 (placeAt b.1 b.2) := by
      rw [← placeAt_of_isPlace hK a1, ← placeAt_of_isPlace hK b1]
      exact congrArg (fun a : Place K ↦ placeAt a.1 a.2) hab
    rw [← back a, ← a2, e, b2, back]
  have hσ' := Finite.injective_iff_bijective.mp hσ
  have hrow (a : Place K) : (σ a).2 = τ a.2 := by
    have h1 := (h a.1 a.1.2 a.2 a.2.2).2.2
    have h2 : placeAt (0 : Fin 6) a.2 = a.2 := by
      change 9 * 0 + (a.2 : ℕ) = a.2
      omega
    refine Fin.ext ?_
    change rowOf (digit x.1 (placeAt a.1 a.2)) % K = rowOf (digit x.1 (placeAt (0 : Fin 6) a.2)) % K
    rw [h1, h2]
  have hτ : Function.Surjective τ := fun r ↦ by
    obtain ⟨a, ha⟩ := hσ'.2 (0, r)
    exact ⟨a.2, by rw [← hrow, ha]⟩
  refine ⟨Equiv.ofBijective σ hσ', Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hτ),
    hrow, fun p hp ↦ ?_⟩
  have e := placeAt_of_isPlace hK hp
  have h1 := (h (place p : Place K).1 (Fin.is_lt _) (place p : Place K).2 (Fin.is_lt _)).1
  rw [e] at h1
  refine ⟨(isPlace_iff.mp h1).1, ?_⟩
  simp only [Equiv.ofBijective_apply, σ, e]

omit [Fintype I] [DecidableEq I] in
lemma maskValue_maskOf {x : ℕ} {σ : Equiv.Perm (Place K)}
    (hσ : ∀ p, isPlace K p = true → digit x p < 54 ∧ place (digit x p) = σ (place p))
    {L : List Pair} (hL : ∀ e ∈ L, isPlace K e.1 = true ∧ isPlace K e.2 = true) (y : Place K → V) :
    maskValue S (maskOf x L) y = pairProd S L (y ∘ σ) := by
  induction L with
  | nil => simp [maskValue, maskOf, pairProd]
  | cons e L ih =>
    obtain ⟨hp, hq⟩ := hL e List.mem_cons_self
    change maskValue S (_ ||| 1 <<< _) y = _
    rw [maskValue_lor, ih fun e h ↦ hL e (.tail _ h), c_code (hσ _ hp).1 (hσ _ hq).1]
    simp [pairProd, (hσ _ hp).2, (hσ _ hq).2]

/-- A mean over the labels in all places that does not change if the places are permuted along the
names. -/
structure IsMean (M : ((Place K → V) → ℝ) → ℝ) : Prop where
  add : ∀ F G, M (fun y ↦ F y + G y) = M F + M G
  mul_left : ∀ (a : ℝ) F, M (fun y ↦ a * F y) = a * M F
  comp : ∀ (σ : Equiv.Perm (Place K)) (τ : Equiv.Perm (Fin K)), (∀ p, (σ p).2 = τ p.2) →
    ∀ F, M (fun y ↦ F (y ∘ σ)) = M F

variable (S) in
omit [NeZero K] [DecidableEq I] in
lemma isMean_mean : IsMean fun F : (Place K → V) → ℝ ↦ S.mean fun _ y ↦ F y :=
  ⟨fun F G ↦ S.mean_add (fun _ ↦ F) fun _ ↦ G, fun a F ↦ S.mean_mul_left a fun _ ↦ F, S.mean_comp⟩

variable {M : ((Place K → V) → ℝ) → ℝ}

omit [NeZero K] [Fintype V] in
lemma IsMean.zero (hM : IsMean M) : M (fun _ ↦ 0) = 0 := by
  simpa using hM.mul_left 0 fun _ ↦ 0

variable (S t M) in
/-- The mean of the collected products. -/
noncomputable def Table.value : Table → ℝ
  | nil => 0
  | node l k a r => value l + (a.eval t * M (maskValue S k) + value r)

omit [Fintype I] [DecidableEq I] in
lemma Table.value_insert (k : ℕ) (a : Coeff) (T : Table) :
    (T.insert k a).value S t M = a.eval t * M (maskValue S k) + T.value S t M := by
  induction T with
  | nil => simp [insert, value]
  | node l k' b r ihl ihr =>
    unfold insert
    cases h : Nat.beq k k'
    · cases Nat.blt k k'
      · simp only [Bool.cond_false, value, ihr]; ring
      · simp only [Bool.cond_false, Bool.cond_true, value, ihl]; ring
    · rw [Nat.beq_eq] at h
      simp only [Bool.cond_true, value, Coeff.eval_add, h]
      ring

omit [Fintype I] [DecidableEq I] in
lemma Table.value_of_isZero {T : Table} (h : T.isZero = true) : T.value S t M = 0 := by
  induction T with
  | nil => rfl
  | node l k a r ihl ihr =>
    simp only [isZero, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Int.natAbs_eq_zero] at h
    rw [value, ihl h.2.1, ihr h.2.2, Coeff.eval_eq_zero t h.1]
    ring

omit [Fintype I] [DecidableEq I] in
/-- **A polynomial that cancels has the mean zero.** -/
theorem IsMean.eval_eq_zero (hM : IsMean M) (hK : K ≤ 9) {perms : List (ℕ × ℕ)} {W : List ℕ}
    {p : Poly} (h : cancels K perms W p = true) : M (eval S t p) = 0 := by
  simp only [cancels, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨hperms, hW⟩, hp, hlen, h0⟩ := h
  have key (T : Table) : (collect perms p W T).value S t M = M (eval S t p) + T.value S t M := by
    clear h0
    induction p generalizing W T with
    | nil =>
      have e : eval S t [] = fun _ : Place K → V ↦ (0 : ℝ) := funext (eval_nil S t)
      rw [e, hM.zero, zero_add]
      cases W <;> rfl
    | cons s p ih =>
      cases W with
      | nil => simp at hlen
      | cons w W =>
        have hw := hW w List.mem_cons_self
        obtain ⟨σ, τ, hτ, hσ⟩ := exists_perm hK (hperms _ (List.getElem_mem hw))
        have hs := hp s List.mem_cons_self
        rw [collect, ih (fun w h ↦ hW w (.tail _ h)) (fun s h ↦ hp s (.tail _ h))
          (by simpa using hlen), Table.value_insert,
          show perms.getD w (0, 0) = perms[w] by simp [List.getD, hw],
          show maskValue S (maskOf perms[w].1 s.2) = fun y ↦ pairProd S s.2 (y ∘ σ) from
            funext (maskValue_maskOf hσ hs), hM.comp σ τ hτ (pairProd S s.2)]
        have e : eval S t (s :: p) = fun y : Place K → V ↦
            s.1.eval t * pairProd S s.2 y + eval S t p y := by
          funext y
          simp [eval]
        rw [e, hM.add, hM.mul_left]
        ring
  have := key .nil
  rw [Table.value_of_isZero h0] at this
  simpa [Table.value] using this.symm

/-- **A certified goal has a nonnegative mean.** -/
theorem mean_goal_nonneg (hn : n.Fits S K t) (hI : K ≤ Fintype.card I) (ht : 0 ≤ t)
    (half : Half S) {terms : List Term}
    {goal : Poly} {perms : List (ℕ × ℕ)} {W : List ℕ}
    (h : certifies n terms goal perms W = true) :
    0 ≤ S.mean fun _ (y : Place K → V) ↦ eval S t goal y := by
  simp only [certifies, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hv, h⟩ := h
  rw [hn.2.1] at h
  have h0 := (isMean_mean S).eval_eq_zero (S := S) (t := t) hn.2.2 h
  simp only [eval_append, eval_smul, Coeff.eval_singleton, S.mean_add, S.mean_mul_left] at h0
  have h1 : 0 ≤ S.mean fun _ (y : Place K → V) ↦ eval S t (terms.flatMap (Term.poly n)) y := by
    clear h h0
    induction terms with
    | nil => simp [eval, System.mean, System.label, expect]
    | cons s l ih =>
      simp only [List.flatMap_cons, eval_append, S.mean_add]
      exact add_nonneg (mean_term_nonneg hn hI ht half (hv s List.mem_cons_self))
        (ih fun s h ↦ hv s (.tail _ h))
  push_cast at h0
  linarith

end ClearSets.FourRows
