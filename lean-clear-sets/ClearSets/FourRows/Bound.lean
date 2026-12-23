module

public import ClearSets.FourRows.Soundness
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting conflicts

One label is drawn from each of `n` rows. For one choice let `h i` be the number of conflicts of
the label of the row `i`, `H` the sum of these numbers and `u` the number of rows whose label has no
conflict.

* `first_lower`: products with `n - c - m * H`.
* `first_pairs`: products with `∑ i, h i * (h i - 1)`.
* `quadruples_ge`: a lower bound for `u * (u - 1) * (u - 2) * (u - 3)` by such products.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

variable {I V : Type*} [Fintype V] (S : System I V) {K : ℕ} [NeZero K] {t : ℝ}

/-! ### One choice of labels -/

variable [Fintype I]

open scoped Classical in
/-- The number of rows whose label has no conflict. -/
noncomputable def free (x : I → V) : ℕ := #{i | ∀ j, S.c (x i) (x j) = 0}

/-- The number of conflicts of the label of the row `i`. -/
def hits (x : I → V) (i : I) : ℝ := ∑ j, S.c (x i) (x j)

variable [DecidableEq I]

/-- The sum over all choices `f` of the rows for the names, of the mean over the labels `x`. -/
noncomputable def first (F : (Fin K ↪ I) → (I → V) → ℝ) : ℝ :=
  ∑ f : Fin K ↪ I, expect S.prob (F f)

lemma expect_add {P : Type*} [Fintype P] [DecidableEq P] (w : P → V → ℝ) (F G : (P → V) → ℝ) :
    expect w (fun x ↦ F x + G x) = expect w F + expect w G := by
  simp only [expect, mul_add, sum_add_distrib]

lemma expect_mul_left {P : Type*} [Fintype P] [DecidableEq P] (w : P → V → ℝ) (a : ℝ)
    (F : (P → V) → ℝ) : expect w (fun x ↦ a * F x) = a * expect w F := by
  simp only [expect, mul_sum, mul_left_comm]

lemma expect_sum {ι P : Type*} [Fintype P] [DecidableEq P] (w : P → V → ℝ) (s : Finset ι)
    (F : ι → (P → V) → ℝ) : expect w (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, expect w (F k) := by
  simp only [expect, mul_sum]
  exact sum_comm

lemma expect_mono {F G : (I → V) → ℝ} (h : ∀ x, F x ≤ G x) :
    expect S.prob F ≤ expect S.prob G :=
  sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ ↦ S.prob_nonneg _ _)

omit [NeZero K] in
lemma first_add (F G : (Fin K ↪ I) → (I → V) → ℝ) :
    first S (fun f x ↦ F f x + G f x) = first S F + first S G := by
  simp only [first, expect_add, sum_add_distrib]

omit [NeZero K] in
lemma first_mul_left (a : ℝ) (F : (Fin K ↪ I) → (I → V) → ℝ) :
    first S (fun f x ↦ a * F f x) = a * first S F := by
  simp only [first, expect_mul_left, mul_sum]

omit [NeZero K] in
lemma first_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin K ↪ I) → (I → V) → ℝ) :
    first S (fun f x ↦ ∑ k ∈ s, F k f x) = ∑ k ∈ s, first S (F k) := by
  simp only [first, expect_sum]
  exact sum_comm

variable {S}

/-- A polynomial with the copy `0` only. -/
lemma mean_eq_first {p : Poly} (hp : p.low K 1 = true) :
    S.mean (fun _ (y : Place K → V) ↦ eval S t p y) =
      first S fun (f : Fin K ↪ I) x ↦ eval S t p fun q ↦ x (f q.2) := by
  unfold System.mean first
  refine sum_congr rfl fun f _ ↦ ?_
  have h := S.label_first f fun z ↦ eval S t p fun q ↦ z q.2
  refine Eq.trans (congrArg _ (funext fun y ↦ eval_congr hp fun q _ hq ↦ ?_))
    (h.trans (by congr!))
  have : (place q : Place K) = (0, (place q : Place K).2) := by
    refine Prod.ext (Fin.ext ?_) rfl
    simp only [place, Fin.val_ofNat, Fin.val_zero]
    omega
  exact congrArg y this

variable {n : Size}

/-- The number of conflicts of the label of one name. -/
lemma first_joins (hn : n.Fits S K t) {r a : ℕ} (hr : r < K) (ha : a < r) {p : Poly}
    (hp : p.low r 1 = true) {W : (Fin K ↪ I) → (I → V) → ℝ}
    (hW : ∀ f f' : Fin K ↪ I, (∀ b : Fin K, (b : ℕ) < r → f b = f' b) → W f = W f') :
    first S (fun (f : Fin K ↪ I) x ↦
      eval S t p (fun q ↦ x (f q.2)) * W f x * hits S x (f (place a).2)) =
    first S fun (f : Fin K ↪ I) x ↦
      eval S t (Poly.joins n r 0 a p) (fun q ↦ x (f q.2)) * W f x := by
  have hK := hn.2.2
  have hra : rowOf a = a := Nat.mod_eq_of_lt (by omega)
  have row {b : ℕ} (hb : rowOf b < r) : ((place b : Place K).2 : ℕ) = rowOf b := by
    simp only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hb.trans hr)]
  have hpa : ((place a : Place K).2 : ℕ) < r := by rwa [row (by rwa [hra]), hra]
  let g (f : Fin K ↪ I) (i : I) : ℝ := expect S.prob fun x ↦
    eval S t p (fun q ↦ x (f q.2)) * W f x * S.c (x (f (place a).2)) (x i)
  have hg (f f' : Fin K ↪ I) (h : ∀ b : Fin K, (b : ℕ) < r → f b = f' b) : g f = g f' := by
    funext i
    refine congrArg (expect S.prob) (funext fun x ↦ ?_)
    rw [h _ hpa, hW f f' h, eval_congr (y' := fun q ↦ x (f' q.2)) hp fun q hq _ ↦ by
      rw [h _ (by rwa [row hq])]]
  have left (f : Fin K ↪ I) : (expect S.prob fun x ↦
      eval S t p (fun q ↦ x (f q.2)) * W f x * hits S x (f (place a).2)) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ (place a : Place K).2), g f (f b) +
        ∑ i ∈ rest r f, g f i := by
    have h1 : (expect S.prob fun x ↦
        eval S t p (fun q ↦ x (f q.2)) * W f x * hits S x (f (place a).2)) = ∑ i, g f i := by
      simp only [hits, mul_sum (s := (univ : Finset I)), expect_sum, g]
    rw [h1, sum_split (r := r) f, ← filter_filter, sum_filter _ (s := univ.filter _)]
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h]
      simp [g, S.c_self, expect]
  have right (f : Fin K ↪ I) : (expect S.prob fun x ↦
      eval S t (Poly.joins n r 0 a p) (fun q ↦ x (f q.2)) * W f x) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ (place a : Place K).2), g f (f b) +
        (Fintype.card I - r) * g f (f ⟨r, hr⟩) := by
    simp only [g, ← expect_sum, ← expect_mul_left, ← expect_add]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [eval_joins hn hr.le (by norm_num : 0 < 6) (by rwa [hra]), dite_eq_left hr, add_mul, sum_mul]
    congr 1
    · exact sum_congr rfl fun b _ ↦ by ring
    · ring
  simp only [first, left, right, sum_add_distrib]
  rw [sum_new hr g hg, mul_sum]

lemma low_succ {r k : ℕ} {p : Poly} (hp : p.low r k = true) : p.low (r + 1) k = true := by
  simp only [Poly.low, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hp ⊢
  intro s hs e he
  have := hp s hs e he
  omega

/-- **Products with the number of conflicts.** -/
theorem first_lower (hn : n.Fits S K t) {r c m : ℕ} (hr : r + 1 < K) {p : Poly}
    (hp : p.low r 1 = true) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (Poly.lower n r c m p) (fun q ↦ x (f q.2)) * W x) =
      first S fun (f : Fin K ↪ I) x ↦
        eval S t p (fun q ↦ x (f q.2)) * ((Fintype.card I - c - m * ∑ i, hits S x i) * W x) := by
  have hK := hn.2.2
  have hr' : r < K := by omega
  have minus (b : ℕ) : (n.minus b).eval t = Fintype.card I - b := by
    rw [hn.1]
    simp only [Size.minus, Coeff.eval]
    push_cast
    ring
  have name {b : ℕ} (hb : b < K) : (place b : Place K).2 = ⟨b, hb⟩ := by
    refine Fin.ext ?_
    have : rowOf b = b := Nat.mod_eq_of_lt (by omega)
    simp only [place, Fin.val_ofNat, this, Nat.mod_eq_of_lt hb]
  let g (f : Fin K ↪ I) (i : I) : ℝ := expect S.prob fun x ↦
    eval S t p (fun q ↦ x (f q.2)) * W x * hits S x i
  have hg (f f' : Fin K ↪ I) (h : ∀ b : Fin K, (b : ℕ) < r → f b = f' b) : g f = g f' := by
    funext i
    refine congrArg (expect S.prob) (funext fun x ↦ ?_)
    rw [eval_congr (y' := fun q ↦ x (f' q.2)) hp fun q hq _ ↦ by
      rw [h _ (by simpa only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hq.trans hr')] using hq)]]
  have old : ∑ f : Fin K ↪ I, ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r), g f (f b) =
      ∑ b ∈ range r, first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x := by
    rw [sum_comm, ← sum_names hr'.le]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [← first_joins hn hr' (mem_filter.mp hb).2 hp fun _ _ _ ↦ rfl, name b.2]
    rfl
  have new : ∑ f : Fin K ↪ I, g f (f ⟨r, hr'⟩) = first S fun (f : Fin K ↪ I) x ↦
      eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x := by
    rw [← first_joins hn hr (Nat.lt_succ_self r) (low_succ hp) fun _ _ _ ↦ rfl, name hr']
    rfl
  have total : (first S fun (f : Fin K ↪ I) x ↦
      eval S t p (fun q ↦ x (f q.2)) * W x * ∑ i, hits S x i) =
      ∑ b ∈ range r, (first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x) +
      (Fintype.card I - r) * first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x := by
    rw [← old, ← new, ← sum_new hr' g hg, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [← sum_split f (g f)]
    simp only [mul_sum, expect_sum, g]
  have e1 (f : Fin K ↪ I) (x : I → V) :
      eval S t (Poly.lower n r c m p) (fun q ↦ x (f q.2)) * W x =
        (Fintype.card I - c) * (eval S t p (fun q ↦ x (f q.2)) * W x) +
        -m * (∑ b ∈ range r, eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x +
          (Fintype.card I - r) *
            (eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x)) := by
    rw [Poly.lower, eval_append, eval_smul, eval_smul, eval_append, eval_smul, eval_flatMap,
      sum_map_range', minus, minus, Coeff.eval_singleton, ← sum_mul]
    push_cast
    ring
  have e2 (f : Fin K ↪ I) (x : I → V) :
      eval S t p (fun q ↦ x (f q.2)) * ((Fintype.card I - c - m * ∑ i, hits S x i) * W x) =
        (Fintype.card I - c) * (eval S t p (fun q ↦ x (f q.2)) * W x) +
        -m * (eval S t p (fun q ↦ x (f q.2)) * W x * ∑ i, hits S x i) := by ring
  simp only [e1, e2, first_add, first_mul_left, first_sum, total]

/-! ### Collected products -/

omit [NeZero K] in
/-- The rows for the names can be permuted, if the other factor does not depend on them. -/
lemma isMean_first (W : (I → V) → ℝ) :
    IsMean fun F : (Place K → V) → ℝ ↦ first S fun f x ↦ F (fun q ↦ x (f q.2)) * W x := by
  refine ⟨fun F G ↦ ?_, fun a F ↦ ?_, fun σ τ h F ↦ ?_⟩
  · simp only [add_mul, first_add]
  · simp only [mul_assoc, first_mul_left]
  · let T : (Fin K ↪ I) ≃ (Fin K ↪ I) :=
      { toFun := fun f ↦ τ.toEmbedding.trans f
        invFun := fun f ↦ τ.symm.toEmbedding.trans f
        left_inv := fun f ↦ by ext; simp
        right_inv := fun f ↦ by ext; simp }
    refine Eq.trans ?_ (T.sum_comp fun f ↦ expect S.prob fun x ↦ F (fun q ↦ x (f q.2)) * W x)
    refine sum_congr rfl fun f _ ↦ congrArg _ (funext fun x ↦ ?_)
    have : (fun q : Place K ↦ x (f q.2)) ∘ σ = fun q ↦ x (T f q.2) := by
      funext q
      simp [T, h]
    change F ((fun q : Place K ↦ x (f q.2)) ∘ σ) * W x = _
    rw [this]

/-- Two polynomials that are equal up to permutations. -/
lemma first_eq_of_cancels (hK : K ≤ 8) {p q : Poly} {perms : List (ℕ × ℕ)} {w : List ℕ}
    (h : cancels K perms w (p ++ Poly.smul [-1] q) = true) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t p (fun q ↦ x (f q.2)) * W x) =
      first S fun (f : Fin K ↪ I) x ↦ eval S t q (fun q ↦ x (f q.2)) * W x := by
  have h0 := (isMean_first (K := K) (S := S) W).eval_eq_zero (S := S) (t := t) hK h
  have e : eval S t (p ++ Poly.smul [-1] q) =
      fun y : Place K → V ↦ eval S t p y + -1 * eval S t q y := by
    funext y
    rw [eval_append, eval_smul, Coeff.eval_singleton]
    push_cast
    rfl
  have h1 := (isMean_first (K := K) (S := S) W).add (eval S t p) fun y ↦ -1 * eval S t q y
  have h2 := (isMean_first (K := K) (S := S) W).mul_left (-1) (eval S t q)
  rw [e] at h0
  beta_reduce at h0 h1 h2
  linarith

/-! ### Two conflicts of one label -/

/-- **Products with the number of pairs of conflicts.** -/
theorem first_pairs (hn : n.Fits S K t) (hK : 3 ≤ K) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦
      eval S t [(Coeff.falling n 3 [1], [(0, 1), (0, 2)])] (fun q ↦ x (f q.2)) * W x) =
    first S fun (_ : Fin K ↪ I) x ↦ (∑ i, hits S x i * (hits S x i - 1)) * W x := by
  have h0 : 0 < K := by omega
  have name : (place 0 : Place K).2 = ⟨0, h0⟩ := Fin.ext (Nat.zero_mod K)
  let q := Poly.joins n 1 0 0 [([1], [])]
  have hn2 := hn.2.1
  have hq : q.low 2 1 = true := by
    have : Nat.blt 1 n.names = true := by rw [Nat.blt_eq]; omega
    simp only [q, Poly.joins, this]
    rfl
  have s1 := first_joins hn (r := 1) (a := 0) (by omega) one_pos (p := [([1], [])]) rfl
    (W := fun _ ↦ W) fun _ _ _ ↦ rfl
  have s2 := first_joins hn (r := 2) (a := 0) (by omega) two_pos (p := q) hq
    (W := fun _ ↦ W) fun _ _ _ ↦ rfl
  have s3 := first_joins hn (r := 1) (a := 0) (by omega) one_pos (p := [([1], [])]) rfl
    (W := fun f x ↦ W x * hits S x (f ⟨0, h0⟩)) fun f f' h ↦ by rw [h ⟨0, h0⟩ one_pos]
  simp only [name, eval_const, Coeff.eval_singleton, Int.cast_one, one_mul] at s1 s2 s3
  have minus (b : ℕ) : (n.minus b).eval t = Fintype.card I - b := by
    rw [hn.1]
    simp only [Size.minus, Coeff.eval]
    push_cast
    ring
  -- both sides are sums over the row with the name `0`
  have right : first S (fun (_ : Fin K ↪ I) x ↦ (∑ i, hits S x i * (hits S x i - 1)) * W x) =
      Fintype.card I * first S fun (f : Fin K ↪ I) x ↦
        hits S x (f ⟨0, h0⟩) * (hits S x (f ⟨0, h0⟩) - 1) * W x := by
    have := sum_new h0 (fun (_ : Fin K ↪ I) i ↦
      expect S.prob fun x ↦ hits S x i * (hits S x i - 1) * W x) fun _ _ _ ↦ rfl
    rw [Nat.cast_zero, sub_zero] at this
    refine Eq.trans ?_ this
    refine sum_congr rfl fun f _ ↦ ?_
    have hr : rest 0 f = univ := by ext; simp [mem_rest]
    rw [hr, ← expect_sum]
    exact congrArg _ (funext fun x ↦ sum_mul _ _ _)
  have left (f : Fin K ↪ I) (x : I → V) :
      eval S t [(Coeff.falling n 3 [1], [(0, 1), (0, 2)])] (fun q ↦ x (f q.2)) * W x =
        Fintype.card I * (eval S t (Poly.joins n 2 0 0 q) (fun q ↦ x (f q.2)) * W x +
          -1 * (eval S t q (fun q ↦ x (f q.2)) * W x)) := by
    have b1 : Nat.blt 1 n.names = true := by rw [Nat.blt_eq]; omega
    have b2 : Nat.blt 2 n.names = true := by rw [Nat.blt_eq]; omega
    have e1 : Poly.joins n 2 0 0 q =
        Poly.times (0, 1) q ++ Poly.smul (n.minus 2) (Poly.times (0, 2) q) := by
      rw [Poly.joins, b2, show List.range' 0 2 = [0, 1] from rfl, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    have e2 : q = Poly.smul (n.minus 1) (Poly.times (0, 1) [([1], [])]) := by
      simp only [q, Poly.joins, b1]
      rfl
    rw [e1, eval_append, eval_smul, eval_times, eval_times, e2, eval_smul, eval_times, eval_const]
    simp only [eval, pairProd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.prod_cons, List.prod_nil, Coeff.eval_falling, Coeff.eval_singleton, minus, ← hn.1,
      prod_range_succ, prod_range_zero]
    rcases S.c_eq (x (f (place 0 : Place K).2)) (x (f (place 1 : Place K).2)) with h | h <;>
      rw [h] <;> push_cast <;> ring
  rw [right]
  simp only [left, first_mul_left, first_add]
  rw [← s1, ← s2]
  have e3 : (first S fun (f : Fin K ↪ I) x ↦
      eval S t q (fun q ↦ x (f q.2)) * W x * hits S x (f ⟨0, h0⟩)) =
      first S fun (f : Fin K ↪ I) x ↦ W x * hits S x (f ⟨0, h0⟩) * hits S x (f ⟨0, h0⟩) := by
    rw [s3]
    exact congrArg _ (funext fun f ↦ funext fun x ↦ mul_assoc _ _ _)
  rw [e3, ← first_mul_left, ← first_add]
  exact congrArg _ (congrArg _ (funext fun f ↦ funext fun x ↦ by ring))

/-! ### Constants -/

lemma expect_const (a : ℝ) : (expect S.prob fun _ : I → V ↦ a) = a := by
  rw [expect, ← sum_mul, sum_prod_eq_one S.sum_prob, one_mul]

omit [NeZero K] in
/-- The rows for the names do not matter for a function of the labels. -/
lemma first_const (F : (I → V) → ℝ) :
    ∃ N : ℝ, (K ≤ Fintype.card I → 0 < N) ∧
      first S (fun (_ : Fin K ↪ I) x ↦ F x) = N * expect S.prob F := by
  classical
  refine ⟨Fintype.card (Fin K ↪ I), fun h ↦ ?_, ?_⟩
  · have := Function.Embedding.nonempty_of_card_le (α := Fin K) (β := I) (by simpa using h)
    exact_mod_cast Fintype.card_pos
  · simp only [first, sum_const, card_univ, nsmul_eq_mul]

/-! ### One conflict graph -/

/-- The number of ordered quadruples from `u` things. -/
def quadruples (u : ℕ) : ℕ := u * (u - 1) * (u - 2) * (u - 3)

lemma quadruples_mono {u v : ℕ} (h : u ≤ v) : quadruples u ≤ quadruples v :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)) (by omega)

lemma cast_quadruples (z : ℕ) :
    (quadruples z : ℝ) = (z : ℝ) * (z - 1) * (z - 2) * (z - 3) := by
  rcases z with _ | _ | _ | z
  · simp [quadruples]
  · simp [quadruples]
  · simp [quadruples]
  · simp only [quadruples, Nat.add_sub_cancel, show z + 1 + 1 + 1 - 2 = z + 1 by omega,
      show z + 1 + 1 + 1 - 3 = z by omega]
    push_cast
    ring

omit [DecidableEq I] in
/-- **The bound for one conflict graph.** For more than `n` conflicts at all labels the product of
the four factors can be positive. Then the second part of the left side makes up for it. -/
lemma quadruples_ge (hI : 4 ≤ Fintype.card I) (x : I → V) {n H : ℝ} (hn : n = Fintype.card I)
    (hH : H = ∑ i, hits S x i) :
    16 * ((n - H) * (n - 1 - H) * (n - 2 - H) * (n - 3 - H)) -
      4 * n * ((∑ i, hits S x i * (hits S x i - 1)) * (n - 2 * H) ^ 2) ≤
        16 * quadruples (free S x) := by
  classical
  have whole (i j : I) : ∃ m : ℕ, S.c (x i) (x j) = m := by
    rcases S.c_eq (x i) (x j) with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  choose m hm using whole
  have hh (i : I) : hits S x i = (∑ j, m i j : ℕ) := by simp [hits, hm]
  have key : Fintype.card I ≤ free S x + ∑ i, ∑ j, m i j := by
    rw [free, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
      fun i ↦ ∀ j, S.c (x i) (x j) = 0, card_eq_sum_ones (univ.filter fun i ↦ ¬ _)]
    refine Nat.add_le_add_left (le_trans (sum_le_sum fun i hi ↦ ?_)
      (sum_le_sum_of_subset (filter_subset _ _))) _
    obtain ⟨j, hj⟩ := not_forall.mp (mem_filter.mp hi).2
    rw [hm] at hj
    exact (Nat.one_le_iff_ne_zero.mpr fun h ↦ hj (by rw [h, Nat.cast_zero])).trans
      (single_le_sum (f := m i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
  have hH' : H = (∑ i, ∑ j, m i j : ℕ) := by rw [hH]; simp only [hh]; push_cast; rfl
  have hn4 : 4 ≤ n := by rw [hn]; exact_mod_cast hI
  rcases Nat.le_total (∑ i, ∑ j, m i j) (Fintype.card I) with hle | hle
  · have h1 : 0 ≤ ∑ i, hits S x i * (hits S x i - 1) := sum_nonneg fun i _ ↦ by
      rw [hh]
      rcases Nat.eq_zero_or_pos (∑ j, m i j) with h | h
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))
    have h2 : (quadruples (Fintype.card I - ∑ i, ∑ j, m i j) : ℝ) ≤ quadruples (free S x) := by
      exact_mod_cast quadruples_mono (by omega)
    rw [cast_quadruples, Nat.cast_sub hle, ← hn, ← hH'] at h2
    have h3 : 0 ≤ 4 * n * ((∑ i, hits S x i * (hits S x i - 1)) * (n - 2 * H) ^ 2) := by positivity
    linarith
  · obtain ⟨w, hw⟩ : ∃ w, w = H - n := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by
      rw [hw, hH', hn]
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    have h1 : H * w ≤ n * ∑ i, hits S x i * (hits S x i - 1) := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset I)) (f := fun i ↦ hits S x i)
      have h3 : ∑ i, hits S x i * (hits S x i - 1) = ∑ i, hits S x i ^ 2 - H := by
        rw [hH, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [card_univ, ← hn, ← hH] at h2
      rw [h3, hw]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n - 2 * H))
    have h3 : (0 : ℝ) ≤ quadruples (free S x) := Nat.cast_nonneg _
    have h4 : 4 * ((w + 1) * (w + 2) * (w + 3)) ≤ (n + w) * (n + 2 * w) ^ 2 := by
      have h5 : (4 + w) * (4 + 2 * w) ^ 2 ≤ (n + w) * (n + 2 * w) ^ 2 := by gcongr
      nlinarith [mul_nonneg hw0 hw0]
    have h5 := mul_le_mul_of_nonneg_left h4 hw0
    obtain rfl : H = n + w := by linarith
    nlinarith

end ClearSets.FourRows
