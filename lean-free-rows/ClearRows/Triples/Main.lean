module

public import ClearRows.Triples.Soundness
import ClearRows.Triples.Data.Rows4
import ClearRows.Triples.Data.Rows5
import ClearRows.Triples.Data.Rows6
import ClearRows.Triples.Data.Rows7
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three rows without conflict

One label is drawn from each of `n ≥ 4` rows, and `u` is the number of rows whose label has no
conflict.

* `Tree.eval_le`: the bound for all conflict graphs.
* `first_lower`: products with the number of conflicts.
* `le_expect`: the mean of `u.choose 3` is at least `n.choose 3 / 8`.
-/

@[expose] public section

open Finset Function

namespace ClearRows.Triples

/-- The number of ordered triples from `u` things. -/
def triples (u : ℕ) : ℕ := u * (u - 1) * (u - 2)

lemma triples_mono {u v : ℕ} (h : u ≤ v) : triples u ≤ triples v :=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)

lemma le_triples {z : ℤ} {u : ℕ} (h : z ≤ u) : z * (z - 1) * (z - 2) ≤ triples u := by
  rcases lt_or_ge z 0 with hz | hz
  · have : z * (z - 1) * (z - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos hz.le (by omega)) (by omega)
    exact this.trans (Int.natCast_nonneg _)
  · lift z to ℕ using hz
    have e : (z : ℤ) * (z - 1) * (z - 2) = triples z := by
      rcases z with _ | _ | z
      · simp [triples]
      · simp [triples]
      · simp only [triples, Nat.add_sub_cancel, show z + 1 + 1 - 2 = z by omega]
        push_cast
        ring
    rw [e]
    exact_mod_cast triples_mono (by exact_mod_cast h)

/-! ### All conflict graphs -/

namespace Tree

/-- The value of a tree for the values `v` of the conflict indicators. -/
noncomputable def eval (v : Pair → ℝ) : Tree → List Pair → ℝ
  | zero, _ => 0
  | leaf a, _ => a
  | node l _, [] => l.eval v []
  | node l r, e :: E => l.eval v E + v e * r.eval v E

variable (v : Pair → ℝ)

lemma eval_addLeaf (a : ℤ) (T : Tree) (E : List Pair) :
    (T.addLeaf a).eval v E = a + T.eval v E := by
  induction T generalizing E with
  | zero => simp [addLeaf, eval]
  | leaf b => simp [addLeaf, eval]
  | node l r ihl ihr =>
    cases E with
    | nil => simp only [addLeaf, eval, ihl]
    | cons e E => simp only [addLeaf, eval, ihl]; ring

lemma eval_add (T T' : Tree) (E : List Pair) :
    (T.add T').eval v E = T.eval v E + T'.eval v E := by
  induction T generalizing T' E with
  | zero => simp [add, eval]
  | leaf a => simp only [add, eval_addLeaf, eval]
  | node l r ihl ihr =>
    cases T' <;> cases E <;> simp only [add, eval, eval_addLeaf, ihl, ihr] <;> ring

lemma untouched_eq (m K : ℕ) : untouched m K = #{a ∈ range K | m.testBit a = false} := by
  induction K with
  | zero => simp [untouched]
  | succ K ih =>
    rw [untouched, range_add_one, filter_insert, ih]
    cases h : m.testBit K <;> simp

/-- **The bound for all conflict graphs.** The number `u` is at least the number of names that are
in no pair `e` of `all` with `v e = 1`. -/
theorem eval_le {v : Pair → ℝ} (hv : ∀ e, v e = 0 ∨ v e = 1) {K D u : ℕ} {all : List Pair}
    (hu : ∀ m, (∀ a < K, m.testBit a = false → ∀ e ∈ all, v e = 1 → e.1 ≠ a ∧ e.2 ≠ a) →
      untouched m K ≤ u) {E : List Pair} {m : ℕ} {T : Tree} (h : T.bounded K D E m = true)
    (hm : ∀ a < K, m.testBit a = false → ∀ e ∈ all, v e = 1 → e.1 = a ∨ e.2 = a → e ∈ E) :
    T.eval v E ≤ D * triples u := by
  induction E generalizing m T with
  | nil =>
    have hu := triples_mono (hu m fun a ha h e he h1 ↦ by
      have := hm a ha h e he h1
      simp only [List.not_mem_nil, imp_false, not_or] at this
      exact this)
    rcases T with _ | a | _
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rcases a with a | a
      · simp only [bounded, leafBounded, Nat.ble_eq] at h
        simp only [eval, Int.ofNat_eq_natCast, Int.cast_natCast]
        exact_mod_cast h.trans (Nat.mul_le_mul_left D hu)
      · refine le_trans ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        simp only [eval]
        exact_mod_cast (Int.negSucc_lt_zero a).le
    · simp [bounded, leafBounded] at h
  | cons e E ih =>
    obtain ⟨l, r, hT, h0, h1⟩ : ∃ l r : Tree, T.eval v (e :: E) = l.eval v E + v e * r.eval v E ∧
        l.bounded K D E m = true ∧ (l.add r).bounded K D E
          (Nat.lor m (Nat.lor (Nat.shiftLeft 1 e.1) (Nat.shiftLeft 1 e.2))) = true := by
      rcases T with _ | a | ⟨l, r⟩ <;> simp only [bounded, Bool.and_eq_true] at h
      · exact ⟨zero, zero, by simp [eval], h.1, h.2⟩
      · refine ⟨leaf a, zero, by simp [eval], h.1, ?_⟩
        have : (leaf a).add zero = leaf a := rfl
        rw [this]
        exact h.2
      · exact ⟨l, r, rfl, h.1, h.2⟩
    rw [hT]
    rcases hv e with he | he
    · rw [he, zero_mul, add_zero]
      refine ih h0 fun a ha hma e' he' h1 h2 ↦ ?_
      refine (List.mem_cons.mp (hm a ha hma e' he' h1 h2)).resolve_left fun h ↦ ?_
      rw [h, he] at h1
      exact zero_ne_one h1
    · rw [he, one_mul, ← eval_add]
      refine ih h1 fun a ha hma e' he' h1 h2 ↦ ?_
      change (m ||| (1 <<< e.1 ||| 1 <<< e.2)).testBit a = false at hma
      simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_false_iff_not] at hma
      refine (List.mem_cons.mp (hm a ha hma.1 e' he' h1 h2)).resolve_left fun h ↦ ?_
      rw [h] at h2
      exact h2.elim hma.2.1 hma.2.2

end Tree

lemma mem_namePairs {K : ℕ} {e : Pair} : e ∈ namePairs K ↔ e.1 < e.2 ∧ e.2 < K := by
  obtain ⟨a, b⟩ := e
  simp only [namePairs, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, a, ha, rfl, rfl⟩
    omega
  · intro h
    exact ⟨b, by omega, a, by omega, rfl, rfl⟩

variable {I V : Type*} [Fintype V] (S : System I V) {K : ℕ} [NeZero K] {t : ℝ}

/-- The value of the polynomial of a tree. -/
lemma eval_tree (y : Place K → V) (T : Tree) (E L : List Pair) :
    eval S t (T.poly E L) y =
      pairProd S L y * T.eval (fun e ↦ S.c (y (place e.1)) (y (place e.2))) E := by
  induction T generalizing E L with
  | zero => simp [Tree.poly, Tree.eval, eval]
  | leaf a => simp [Tree.poly, Tree.eval, eval, Coeff.eval, mul_comm]
  | node l r ihl ihr =>
    cases E with
    | nil => simp only [Tree.poly, Tree.eval, ihl]
    | cons e E =>
      simp only [Tree.poly, Tree.eval, eval_append, ihl, ihr, pairProd, List.map_cons,
        List.prod_cons]
      ring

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
    (hp : p.low r 1 = true) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦
      eval S t p (fun q ↦ x (f q.2)) * W x * hits S x (f (place a).2)) =
    first S fun (f : Fin K ↪ I) x ↦ eval S t (Poly.joins n r 0 a p) (fun q ↦ x (f q.2)) * W x := by
  have hK := hn.2.2
  have hra : rowOf a = a := Nat.mod_eq_of_lt (by omega)
  have row {b : ℕ} (hb : rowOf b < r) : ((place b : Place K).2 : ℕ) = rowOf b := by
    simp only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (hb.trans hr)]
  have hpa : ((place a : Place K).2 : ℕ) < r := by rwa [row (by rwa [hra]), hra]
  let g (f : Fin K ↪ I) (i : I) : ℝ := expect S.prob fun x ↦
    eval S t p (fun q ↦ x (f q.2)) * W x * S.c (x (f (place a).2)) (x i)
  have hg (f f' : Fin K ↪ I) (h : ∀ b : Fin K, (b : ℕ) < r → f b = f' b) : g f = g f' := by
    funext i
    refine congrArg (expect S.prob) (funext fun x ↦ ?_)
    rw [h _ hpa, eval_congr (y' := fun q ↦ x (f' q.2)) hp fun q hq _ ↦ by
      rw [h _ (by rwa [row hq])]]
  have left (f : Fin K ↪ I) : (expect S.prob fun x ↦
      eval S t p (fun q ↦ x (f q.2)) * W x * hits S x (f (place a).2)) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ (place a : Place K).2), g f (f b) +
        ∑ i ∈ rest r f, g f i := by
    have h1 : (expect S.prob fun x ↦
        eval S t p (fun q ↦ x (f q.2)) * W x * hits S x (f (place a).2)) = ∑ i, g f i := by
      simp only [hits, mul_sum (s := (univ : Finset I)), expect_sum, g]
    rw [h1, sum_split (r := r) f, ← filter_filter, sum_filter _ (s := univ.filter _)]
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h]
      simp [g, S.c_self, expect]
  have right (f : Fin K ↪ I) : (expect S.prob fun x ↦
      eval S t (Poly.joins n r 0 a p) (fun q ↦ x (f q.2)) * W x) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ (place a : Place K).2), g f (f b) +
        (Fintype.card I - r) * g f (f ⟨r, hr⟩) := by
    simp only [g, ← expect_sum, ← expect_mul_left, ← expect_add]
    refine congrArg _ (funext fun x ↦ ?_)
    rw [eval_joins hn hr.le (by norm_num : 0 < 5) (by rwa [hra]), dite_eq_left hr, add_mul, sum_mul]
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
theorem first_lower (hn : n.Fits S K t) {r c : ℕ} (hr : r + 1 < K) {p : Poly}
    (hp : p.low r 1 = true) (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (Poly.lower n r c p) (fun q ↦ x (f q.2)) * W x) =
      first S fun (f : Fin K ↪ I) x ↦
        eval S t p (fun q ↦ x (f q.2)) * ((Fintype.card I - c - ∑ i, hits S x i) * W x) := by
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
    rw [← first_joins hn hr' (mem_filter.mp hb).2 hp W, name b.2]
    rfl
  have new : ∑ f : Fin K ↪ I, g f (f ⟨r, hr'⟩) = first S fun (f : Fin K ↪ I) x ↦
      eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x := by
    rw [← first_joins hn hr (Nat.lt_succ_self r) (low_succ hp) W, name hr']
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
      eval S t (Poly.lower n r c p) (fun q ↦ x (f q.2)) * W x =
        (Fintype.card I - c) * (eval S t p (fun q ↦ x (f q.2)) * W x) +
        -1 * (∑ b ∈ range r, eval S t (Poly.joins n r 0 b p) (fun q ↦ x (f q.2)) * W x +
          (Fintype.card I - r) *
            (eval S t (Poly.joins n (r + 1) 0 r p) (fun q ↦ x (f q.2)) * W x)) := by
    rw [Poly.lower, eval_append, eval_smul, eval_smul, eval_append, eval_smul, eval_flatMap,
      sum_map_range', minus, minus, Coeff.eval_singleton, ← sum_mul]
    push_cast
    ring
  have e2 (f : Fin K ↪ I) (x : I → V) :
      eval S t p (fun q ↦ x (f q.2)) * ((Fintype.card I - c - ∑ i, hits S x i) * W x) =
        (Fintype.card I - c) * (eval S t p (fun q ↦ x (f q.2)) * W x) +
        -1 * (eval S t p (fun q ↦ x (f q.2)) * W x * ∑ i, hits S x i) := by ring
  simp only [e1, e2, first_add, first_mul_left, first_sum, total]

/-! ### The bound -/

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

/-- At most six rows. -/
lemma le_expect_small (half : Half S) {D c : ℕ} (hD : 0 < D) (hK : K ≤ 6) (hI : Fintype.card I = K)
    {terms : List Term} {T : Tree} {perms : List (ℕ × ℕ)} {W : List ℕ}
    (h : smallCertifies K D c terms T perms W = true) :
    (K * (K - 1) * (K - 2) : ℕ) / 8 ≤ expect S.prob fun x ↦ (triples (free S x) : ℝ) := by
  classical
  simp only [smallCertifies, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hc, hT, hlow⟩, h⟩ := h
  have hn : Size.Fits S K 0 ⟨K, 0, K⟩ := ⟨by simp [hI], rfl, hK⟩
  have h0 := mean_goal_nonneg hn le_rfl half h
  have bound (f : Fin K ↪ I) (x : I → V) :
      eval S 0 (T.poly (namePairs K) []) (fun q : Place K ↦ x (f q.2)) ≤
        D * triples (free S x) := by
    rw [eval_tree]
    have hf : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hI]⟩).2
    simp only [pairProd, List.map_nil, List.prod_nil, one_mul]
    refine Tree.eval_le (all := namePairs K) (fun e ↦ S.c_eq _ _) (fun m hm ↦ ?_) hT
      fun _ _ _ e he _ _ ↦ he
    have name {b : ℕ} (hb : b < K) : (place b : Place K).2 = ⟨b, hb⟩ := by
      refine Fin.ext ?_
      have : rowOf b = b := Nat.mod_eq_of_lt (by omega)
      simp only [place, Fin.val_ofNat, this, Nat.mod_eq_of_lt hb]
    rw [Tree.untouched_eq, free]
    refine card_le_card_of_injOn (fun a ↦ f (Fin.ofNat K a)) (fun a ha ↦ ?_) fun a ha b hb hab ↦ ?_
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha
      have hm := hm a ha.1 ha.2
      have hoa : Fin.ofNat K a = ⟨a, ha.1⟩ := Fin.ext (Nat.mod_eq_of_lt ha.1)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hoa]
      intro j
      obtain ⟨b, rfl⟩ := hf j
      rcases lt_trichotomy a b with hab | hab | hab
      · refine (S.c_eq _ _).resolve_right fun h1 ↦ ?_
        refine (hm (a, b) (mem_namePairs.mpr ⟨hab, b.2⟩) ?_).1 rfl
        rwa [name ha.1, name b.2]
      · rw [show b = ⟨a, ha.1⟩ from Fin.ext hab.symm]
        exact S.c_self _
      · refine (S.c_eq _ _).resolve_right fun h1 ↦ ?_
        refine (hm (b, a) (mem_namePairs.mpr ⟨hab, ha.1⟩) ?_).2 rfl
        rw [name ha.1, name b.2]
        exact (S.c_symm _ _).trans h1
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
      have := congrArg Fin.val (f.injective hab)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] using this
  have low : (T.poly (namePairs K) [] ++ [([-(c : ℤ)], [])]).low K 1 = true := by
    simp only [Poly.low, List.all_append, Bool.and_eq_true] at hlow ⊢
    exact ⟨hlow, rfl⟩
  rw [mean_eq_first low] at h0
  obtain ⟨N, hN, e⟩ := first_const (S := S) (K := K) fun x ↦
    (D : ℝ) * triples (free S x) + -c
  have h1 : 0 ≤ N * expect S.prob fun x ↦ (D : ℝ) * triples (free S x) + -c := by
    rw [← e]
    refine h0.trans (sum_le_sum fun f _ ↦ expect_mono S fun x ↦ ?_)
    dsimp only
    rw [eval_append, eval_const, Coeff.eval_singleton]
    push_cast
    exact add_le_add_left (bound f x) _
  have h2 := nonneg_of_mul_nonneg_right h1 (hN hI.ge)
  rw [expect_add, expect_mul_left, expect_const] at h2
  have hc : (8 * c : ℝ) = D * (K * (K - 1) * (K - 2) : ℕ) := by exact_mod_cast hc
  have hD : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_left ?_ hD
  linarith

omit [DecidableEq I] in
/-- There are at least `n - 2 * h` rows without conflict, where `h` is the number of conflicts. -/
lemma sub_hits_le (x : I → V) :
    ((Fintype.card I : ℝ) - ∑ i, hits S x i) * (Fintype.card I - 1 - ∑ i, hits S x i) *
      (Fintype.card I - 2 - ∑ i, hits S x i) ≤ triples (free S x) := by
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
  have h := le_triples (z := (Fintype.card I : ℤ) - (∑ i, ∑ j, m i j : ℕ)) (u := free S x)
    (by have := Int.ofNat_le.mpr key; push_cast at this ⊢; linarith)
  have h : (((Fintype.card I : ℤ) - (∑ i, ∑ j, m i j : ℕ) : ℤ) : ℝ) *
      (((Fintype.card I : ℤ) - (∑ i, ∑ j, m i j : ℕ) : ℤ) - 1) *
      (((Fintype.card I : ℤ) - (∑ i, ∑ j, m i j : ℕ) : ℤ) - 2) ≤ triples (free S x) := by
    exact_mod_cast h
  refine le_of_eq_of_le ?_ h
  simp only [hh]
  push_cast
  ring

/-- At least seven rows. -/
lemma le_expect_large (half : Half S) (hI : 7 ≤ Fintype.card I) :
    ((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2)) / 8 ≤
      expect S.prob fun x ↦ (triples (free S x) : ℝ) := by
  let t : ℝ := (Fintype.card I - 7 : ℕ)
  have ht : (Fintype.card I : ℝ) = 7 + t := by simp only [t]; rw [Nat.cast_sub hI]; push_cast; ring
  have hn : Size.Fits S 6 t ⟨7, 1, 6⟩ := ⟨by simp [ht], rfl, le_rfl⟩
  have h0 := mean_goal_nonneg hn (Nat.cast_nonneg _) half Rows7.check
  rw [mean_eq_first (by decide +kernel)] at h0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q =
      -190 * ((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2)) := ⟨_, rfl⟩
  have h1 : first S (fun (f : Fin 6 ↪ I) x ↦ eval S t (largeGoal 190) fun q ↦ x (f q.2)) =
      first S fun (_ : Fin 6 ↪ I) x ↦ 1520 * (((Fintype.card I : ℝ) - ∑ i, hits S x i) *
        (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) + q := by
    have step := first_lower hn (r := 4) (c := 2) (by norm_num)
      (p := Poly.lower ⟨7, 1, 6⟩ 2 1 (Poly.lower ⟨7, 1, 6⟩ 0 0 [([1], [])])) (by decide +kernel)
      fun _ ↦ 1
    rw [first_lower hn (r := 2) (c := 1) (by norm_num) (by decide +kernel),
      first_lower hn (r := 0) (c := 0) (by norm_num) (by decide +kernel)] at step
    simp only [mul_one, eval_const, Coeff.eval_singleton, Int.cast_one, one_mul] at step
    simp only [largeGoal, eval_append, eval_smul, first_add, first_mul_left, step, eval_const]
    congr 1
    · congr 1
      · simp [Coeff.eval]
      · refine congrArg (first S) (funext fun _ ↦ funext fun x ↦ ?_)
        push_cast
        ring
    · refine congrArg (first S) (funext fun _ ↦ funext fun x ↦ ?_)
      rw [Coeff.eval_smul, Coeff.eval_mul, Coeff.eval_mul, hq, ht]
      simp only [Size.minus, Coeff.eval]
      push_cast
      ring
  obtain ⟨N, hN, e⟩ := first_const (S := S) (K := 6) fun x ↦
    1520 * (((Fintype.card I : ℝ) - ∑ i, hits S x i) *
      (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) + q
  rw [h1, e] at h0
  have h2 := nonneg_of_mul_nonneg_right h0 (hN (by omega))
  rw [expect_add, expect_mul_left, expect_const, hq] at h2
  have h3 := expect_mono S (sub_hits_le (S := S))
  linarith

/-- **Three rows without conflict.** -/
theorem le_expect (half : Half S) (hI : 4 ≤ Fintype.card I) :
    ((Fintype.card I).choose 3 : ℝ) / 8 ≤ expect S.prob fun x ↦ ((free S x).choose 3 : ℝ) := by
  have six (u : ℕ) : (u.choose 3 : ℝ) = 1 / 6 * triples u := by
    have h := Nat.descFactorial_eq_factorial_mul_choose u 3
    have e : u.descFactorial 3 = triples u := by
      simp only [Nat.descFactorial, triples, Nat.sub_zero]
      ring
    rw [e] at h
    rw [h]
    push_cast [Nat.factorial]
    ring
  simp only [six, expect_mul_left]
  suffices (triples (Fintype.card I) : ℝ) / 8 ≤ expect S.prob fun x ↦ (triples (free S x) : ℝ) by
    linarith
  rcases Nat.lt_or_ge (Fintype.card I) 7 with h | h
  · have h : Fintype.card I = 4 ∨ Fintype.card I = 5 ∨ Fintype.card I = 6 := by omega
    rcases h with h | h | h <;> rw [h]
    · exact le_expect_small half (by norm_num) (by norm_num) h Rows4.check
    · exact le_expect_small half (by norm_num) (by norm_num) h Rows5.check
    · exact le_expect_small half (by norm_num) (by norm_num) h Rows6.check
  · refine le_of_eq_of_le ?_ (le_expect_large half h)
    rw [triples]
    push_cast [Nat.cast_sub (show 1 ≤ Fintype.card I by omega),
      Nat.cast_sub (show 2 ≤ Fintype.card I by omega)]
    rfl

end ClearRows.Triples
