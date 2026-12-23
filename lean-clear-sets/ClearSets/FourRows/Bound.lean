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

* `first_hits`: products with `H`.
* `first_star`: products with `∑ i, h i * (h i - 1) * … * (h i - r + 1)`.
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
lemma first_joins (hn : n.Fits S K t) {r a : ℕ} (hr : n.room r = true) (ha : a < r)
    {p : Poly}
    (hp : p.low r 1 = true) {W : (Fin K ↪ I) → (I → V) → ℝ}
    (hW : ∀ f f' : Fin K ↪ I, (∀ b : Fin K, (b : ℕ) < r → f b = f' b) → W f = W f') :
    first S (fun (f : Fin K ↪ I) x ↦
      eval S t p (fun q ↦ x (f q.2)) * W f x * hits S x (f (place a).2)) =
    first S fun (f : Fin K ↪ I) x ↦
      eval S t (Poly.joins n r 0 a p) (fun q ↦ x (f q.2)) * W f x := by
  have hK := hn.2.2
  replace hr := hn.room hr
  have hr' : r ≤ K := hr.elim le_of_lt fun h ↦ h.1.le
  have hra : rowOf a = a := Nat.mod_eq_of_lt (by omega)
  have row {b : ℕ} (hb : rowOf b < r) : ((place b : Place K).2 : ℕ) = rowOf b := by
    simp only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hb.trans_le hr')]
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
        (Fintype.card I - r) * if h : r < K then g f (f ⟨r, h⟩) else 0 := by
    simp only [eval_joins hn hr' (by norm_num : 0 < 6) (by rwa [hra] : rowOf a < r), add_mul,
      expect_add, sum_mul, expect_sum, mul_assoc, expect_mul_left]
    congr 1
    · refine sum_congr rfl fun b _ ↦ congrArg _ (funext fun x ↦ ?_)
      ring
    · split_ifs
      · refine congrArg _ (congrArg _ (funext fun x ↦ ?_))
        ring
      · simp [expect]
  simp only [first, left, right, sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [sum_new h g hg, mul_sum]
  · simp only [mul_zero, sum_const_zero]
    exact sum_eq_zero fun f _ ↦ by rw [rest_eq_empty (hr.resolve_left h), sum_empty]

lemma low_succ {r k : ℕ} {p : Poly} (hp : p.low r k = true) : p.low (r + 1) k = true := by
  simp only [Poly.low, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hp ⊢
  intro s hs e he
  have := hp s hs e he
  omega

lemma place_name (hK : K ≤ 9) {b : ℕ} (hb : b < K) : (place b : Place K).2 = ⟨b, hb⟩ := by
  refine Fin.ext ?_
  have : rowOf b = b := Nat.mod_eq_of_lt (by omega)
  simp only [place, Fin.val_ofNat, this, Nat.mod_eq_of_lt hb]

omit [NeZero K] [DecidableEq I] in
lemma Size.Fits.minus (hn : n.Fits S K t) (b : ℕ) :
    (n.minus b).eval t = Fintype.card I - b := by
  rw [hn.1]
  simp only [Size.minus, Coeff.eval]
  push_cast
  ring

/-- **Products with the number of conflicts.** -/
theorem first_hits (hn : n.Fits S K t) {r : ℕ} (hr : n.room r = true)
    (hr1 : n.room (n.next r) = true) {p : Poly} (hp : p.low r 1 = true) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (Poly.hits n r p) (fun q ↦ x (f q.2)) * W x) =
      first S fun (f : Fin K ↪ I) x ↦
        eval S t p (fun q ↦ x (f q.2)) * ((∑ i, hits S x i) * W x) := by
  have hK := hn.2.2
  have hrK := hn.room hr
  have hr' : r ≤ K := hrK.elim le_of_lt fun h ↦ h.1.le
  let g (f : Fin K ↪ I) (i : I) : ℝ := expect S.prob fun x ↦
    eval S t p (fun q ↦ x (f q.2)) * W x * hits S x i
  have hg (f f' : Fin K ↪ I) (h : ∀ b : Fin K, (b : ℕ) < r → f b = f' b) : g f = g f' := by
    funext i
    refine congrArg (expect S.prob) (funext fun x ↦ ?_)
    rw [eval_congr (y' := fun q ↦ x (f' q.2)) hp fun q hq _ ↦ by
      rw [h _ (by simpa only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hq.trans_le hr')] using hq)]]
  have old : ∑ f : Fin K ↪ I, ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r), g f (f b) =
      ∑ b ∈ range r, first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x := by
    rw [sum_comm, ← sum_names hr']
    refine sum_congr rfl fun b hb ↦ ?_
    rw [← first_joins hn hr (mem_filter.mp hb).2 hp fun _ _ _ ↦ rfl, place_name hK b.2]
    rfl
  have total : (first S fun (f : Fin K ↪ I) x ↦
      eval S t p (fun q ↦ x (f q.2)) * ((∑ i, hits S x i) * W x)) =
      ∑ b ∈ range r, (first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x) +
      ∑ f : Fin K ↪ I, ∑ i ∈ rest r f, g f i := by
    rw [← old, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ ?_
    rw [← sum_split f (g f), ← expect_sum]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [← mul_sum]
    ring
  rw [total]
  by_cases h : r < K
  · have hb : Nat.blt r n.names = true := by rwa [Nat.blt_eq, hn.2.1]
    have new : ∑ f : Fin K ↪ I, g f (f ⟨r, h⟩) = first S fun (f : Fin K ↪ I) x ↦
        eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x := by
      rw [Size.next, hb, Bool.cond_true] at hr1
      rw [← first_joins hn hr1 (Nat.lt_succ_self r) (low_succ hp) fun _ _ _ ↦ rfl,
        place_name hK h]
      rfl
    rw [sum_new h g hg, new]
    simp only [Poly.hits, hb, Bool.cond_true, eval_append, eval_smul, eval_flatMap, sum_map_range',
      hn.minus, add_mul, sum_mul, first_add, first_sum, mul_assoc, first_mul_left]
  · have hb : Nat.blt r n.names = false := by rwa [← Bool.not_eq_true, Nat.blt_eq, hn.2.1]
    have none : ∑ f : Fin K ↪ I, ∑ i ∈ rest r f, g f i = 0 :=
      sum_eq_zero fun f _ ↦ by rw [rest_eq_empty (hrK.resolve_left h), sum_empty]
    rw [none]
    simp only [Poly.hits, hb, Bool.cond_false, eval_append, eval_nil, eval_flatMap, sum_map_range',
      add_zero, sum_mul, first_sum]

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
lemma first_eq_of_cancels (hK : K ≤ 9) {p q : Poly} {perms : List (ℕ × ℕ)} {w : List ℕ}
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

/-! ### Conflicts of one label -/

/-- The product `x * (x - 1) * … * (x - r + 1)`. -/
def fall (r : ℕ) (x : ℝ) : ℝ := ∏ m ∈ range r, (x - m)

/-- The conflicts of the label with the name `0` with `r` others. -/
def leaves (r : ℕ) : Poly := [([1], (List.range' 1 r).map fun b ↦ (0, b))]

lemma low_leaves {r : ℕ} (hr : r + 1 ≤ 9) : (leaves r).low (r + 1) 1 = true := by
  simp only [leaves, Poly.low, List.all_cons, List.all_nil, Bool.and_true, List.all_map,
    List.all_eq_true, List.mem_range'_1, Function.comp_apply, Bool.and_eq_true, Nat.blt_eq]
  intro b hb
  have h1 : rowOf 0 = 0 := rfl
  have h2 : rowOf b = b := Nat.mod_eq_of_lt (by omega)
  omega

omit [Fintype I] [DecidableEq I] in
lemma eval_leaves_succ (r : ℕ) (y : Place K → V) :
    eval S t (leaves (r + 1)) y =
      eval S t (leaves r) y * S.c (y (place 0)) (y (place (r + 1))) := by
  simp [eval, leaves, pairProd, List.range'_concat, Nat.add_comm 1 r, Coeff.eval]

omit [Fintype I] [DecidableEq I] in
lemma eval_leaves_mul {r b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ r) (y : Place K → V) :
    eval S t (leaves r) y * S.c (y (place 0)) (y (place b)) = eval S t (leaves r) y := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [eval_leaves_succ]
    rcases Nat.lt_or_ge b (r + 1) with h | h
    · rw [mul_right_comm, ih (by omega)]
    · obtain rfl : b = r + 1 := by omega
      rcases S.c_eq (y (place 0)) (y (place (r + 1))) with h | h <;> simp [h]

/-- One more conflict of the label with the name `0`. -/
lemma first_leaves_step (hn : n.Fits S K t) {r : ℕ} (hr : r + 1 < K)
    {W : (Fin K ↪ I) → (I → V) → ℝ}
    (hW : ∀ f f' : Fin K ↪ I, f 0 = f' 0 → W f = W f') :
    first S (fun (f : Fin K ↪ I) x ↦
      eval S t (leaves r) (fun q ↦ x (f q.2)) * W f x * hits S x (f 0)) =
    r * first S (fun (f : Fin K ↪ I) x ↦ eval S t (leaves r) (fun q ↦ x (f q.2)) * W f x) +
      (Fintype.card I - 1 - r) * first S (fun (f : Fin K ↪ I) x ↦
        eval S t (leaves (r + 1)) (fun q ↦ x (f q.2)) * W f x) := by
  have hK := hn.2.2
  have name : (place 0 : Place K).2 = 0 := Fin.ext (Nat.zero_mod K)
  have room : n.room (r + 1) = true := by
    have : Nat.blt (r + 1) n.names = true := by rwa [Nat.blt_eq, hn.2.1]
    rw [Size.room, this, Bool.true_or]
  have h := first_joins hn room r.succ_pos (p := leaves r) (low_leaves (by omega)) (W := W)
    fun f f' h ↦ hW f f' (h 0 r.succ_pos)
  rw [name] at h
  rw [h, ← first_mul_left, ← first_mul_left, ← first_add]
  refine congrArg _ (funext fun f ↦ funext fun x ↦ ?_)
  have hp {b : ℕ} (hb : b < K) : (place b : Place K) = (⟨0, by norm_num⟩, ⟨b, hb⟩) := by
    have := place_placeAt (K := K) (k := 0) (by norm_num) hb hK
    rwa [show placeAt 0 b = b from (congrArg (· + b) (Nat.mul_zero 9)).trans (Nat.zero_add b)]
      at this
  rw [eval_joins hn hr.le (by norm_num) (show rowOf 0 < r + 1 from r.succ_pos),
    dite_eq_left hr, eval_leaves_succ, ← hp hr,
    sum_congr rfl (g := fun _ ↦ eval S t (leaves r) fun q ↦ x (f q.2)) fun b hb ↦ ?_,
    sum_const, nsmul_eq_mul]
  · have : #(univ.filter fun b : Fin K ↦ (b : ℕ) < r + 1 ∧ b ≠ (place 0 : Place K).2) = r := by
      have e : (univ.filter fun b : Fin K ↦ (b : ℕ) < r + 1 ∧ b ≠ (place 0 : Place K).2) =
          (univ.filter fun b : Fin K ↦ (b : ℕ) < r + 1).erase 0 := by
        ext b
        simp only [name, mem_filter, mem_univ, true_and, mem_erase]
        exact and_comm
      have c := sum_names hr.le fun _ ↦ (1 : ℝ)
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at c
      rw [e, card_erase_of_mem (by simp), Nat.cast_injective c, Nat.add_sub_cancel]
    rw [this]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := (mem_filter.mp hb).2
    rw [← hp b.2]
    refine eval_leaves_mul (Nat.one_le_iff_ne_zero.mpr fun h ↦ h2 ?_) (by omega) _
    rw [name]
    exact Fin.ext h

lemma first_leaves (hn : n.Fits S K t) {r : ℕ} (hr : r < K) {W : (Fin K ↪ I) → (I → V) → ℝ}
    (hW : ∀ f f' : Fin K ↪ I, f 0 = f' 0 → W f = W f') :
    (∏ m ∈ range r, ((Fintype.card I : ℝ) - 1 - m)) *
      first S (fun (f : Fin K ↪ I) x ↦ eval S t (leaves r) (fun q ↦ x (f q.2)) * W f x) =
    first S fun (f : Fin K ↪ I) x ↦ fall r (hits S x (f 0)) * W f x := by
  induction r generalizing W with
  | zero => simp [leaves, fall, eval, pairProd, Coeff.eval]
  | succ r ih =>
    have h1 := first_leaves_step hn hr hW
    have h2 := ih (by omega) hW
    have h3 := ih (by omega) (W := fun f x ↦ W f x * hits S x (f 0)) fun f f' h ↦ by
      rw [hW f f' h, h]
    simp only [← mul_assoc] at h3
    rw [prod_range_succ, mul_assoc, ← sub_eq_iff_eq_add'.mpr h1, mul_sub, h3, mul_left_comm, h2,
      sub_eq_add_neg, ← neg_mul, ← first_mul_left, ← first_add]
    refine congrArg _ (funext fun f ↦ funext fun x ↦ ?_)
    rw [fall, fall, prod_range_succ]
    ring

/-- **Products with the number of sets of conflicts of one label.** -/
theorem first_star (hn : n.Fits S K t) {r : ℕ} (hr : r < K) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (Poly.star n r) (fun q ↦ x (f q.2)) * W x) =
      first S fun (_ : Fin K ↪ I) x ↦ (∑ i, fall r (hits S x i)) * W x := by
  have h0 : 0 < K := by omega
  have h := first_leaves hn hr (W := fun _ ↦ W) fun _ _ _ ↦ rfl
  have right := sum_new h0 (fun (_ : Fin K ↪ I) i ↦
    expect S.prob fun x ↦ fall r (hits S x i) * W x) fun _ _ _ ↦ rfl
  have e (f : Fin K ↪ I) : rest 0 f = univ := by ext; simp [mem_rest]
  have whole : first S (fun (_ : Fin K ↪ I) x ↦ (∑ i, fall r (hits S x i)) * W x) =
      ∑ f : Fin K ↪ I, ∑ i ∈ rest 0 f, expect S.prob fun x ↦ fall r (hits S x i) * W x :=
    sum_congr rfl fun f _ ↦ by
      rw [e, ← expect_sum]
      exact congrArg _ (funext fun x ↦ sum_mul _ _ _)
  rw [Nat.cast_zero, sub_zero] at right
  refine Eq.trans ?_ (whole.trans right).symm
  refine Eq.trans ?_ (congrArg _ h)
  rw [← mul_assoc, ← first_mul_left]
  refine congrArg _ (funext fun f ↦ funext fun x ↦ ?_)
  rw [← mul_assoc]
  congr 1
  simp only [Poly.star, leaves, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Coeff.eval_falling, Coeff.eval_singleton, ← hn.1, prod_range_succ']
  push_cast
  simp only [sub_sub, add_comm (1 : ℝ)]
  ring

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
