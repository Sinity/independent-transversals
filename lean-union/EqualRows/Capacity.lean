module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.Order.Compact

/-!
# The capacity form of the greedy bound

Let `q ≥ 0` be weights on the vertices of a finite graph with integer total `n`, and suppose that
every vertex together with its neighbours has weight at most `1`. Then for all weights `w ≥ 0` the
weighted number `i_n(w)` of independent sets of size `n` is at least `∏ (w x / q x) ^ q x`.

Write `w = q u`. The proof is an induction on `n`. Among all `u` between a positive constant and the
given one, take one that minimises `i_n(q u) / ∏ u ^ q`. Let `x` be a vertex with `q x > 0` at which
`u` is largest among the vertices with `q > 0`. If `S` is a random independent set with probability
proportional to `∏_{y ∈ S} w y`, then `x ∈ S` has probability at most `q x`, since otherwise a
smaller value `u x` would give a smaller quotient. (If `u` is constant where `q > 0`, some `x` has
this property, because the probabilities have the same sum as `q`.) This says that `u x * i_{n-1}(w
off x) ≤ i_n(w)`, where the sets counted on the left avoid `x` and its neighbours. By induction
`i_{n-1}(w off x) ≥ ∏ u ^ p` for some `p ≤ q` of total `n - 1`, and since `u x` is the largest
value, `u x * ∏ u ^ p ≥ ∏ u ^ q`.
-/

@[expose] public section

namespace EqualRows
open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} {p q u w : V → ℝ}

open scoped Classical in
/-- The sum of `∏ x ∈ S, w x` over all independent sets `S` of size `n`. -/
noncomputable def indepSum (G : SimpleGraph V) (n : ℕ) (w : V → ℝ) : ℝ :=
  ∑ S : Finset V with G.IsNIndepSet n S, ∏ x ∈ S, w x

open scoped Classical in
/-- The part of `indepSum G n w` that comes from the sets containing `x`. -/
noncomputable def indepSumAt (G : SimpleGraph V) (n : ℕ) (w : V → ℝ) (x : V) : ℝ :=
  ∑ S : Finset V with G.IsNIndepSet n S ∧ x ∈ S, ∏ y ∈ S, w y

open scoped Classical in
/-- Every vertex together with its neighbours has weight at most `1`. -/
def LightNeighbourhoods (G : SimpleGraph V) (q : V → ℝ) : Prop :=
  ∀ x, q x + ∑ y with G.Adj x y, q y ≤ 1

theorem indepSum_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ indepSum G n w :=
  sum_nonneg fun _ _ => prod_nonneg fun x _ => hw x

theorem indepSumAt_nonneg (hw : ∀ x, 0 ≤ w x) (x : V) : 0 ≤ indepSumAt G n w x :=
  sum_nonneg fun _ _ => prod_nonneg fun x _ => hw x

theorem indepSum_mono (hw : ∀ x, 0 ≤ w x) (h : ∀ x, w x ≤ u x) :
    indepSum G n w ≤ indepSum G n u :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun x _ => hw x) fun x _ => h x

/-- Every independent set of size `n` is counted for each of its `n` members. -/
theorem sum_indepSumAt (G : SimpleGraph V) (n : ℕ) (w : V → ℝ) :
    ∑ x, indepSumAt G n w x = n * indepSum G n w := by
  classical
  simp only [indepSumAt, indepSum, mul_sum]
  rw [sum_comm' (t' := {S : Finset V | G.IsNIndepSet n S}) (s' := fun S => S)
    fun x S => by simp [and_comm]]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_const, (mem_filter.1 hS).2.card_eq, nsmul_eq_mul]

open scoped Classical in
/-- Multiplying the weight of `x` by `s` multiplies the part of the sets containing `x` by `s`. -/
theorem indepSum_update (G : SimpleGraph V) (n : ℕ) (w : V → ℝ) (x : V) (s : ℝ) :
    indepSum G n (Function.update w x (s * w x)) =
      indepSum G n w - (1 - s) * indepSumAt G n w x := by
  have key : ∀ S : Finset V, ∏ y ∈ S, Function.update w x (s * w x) y =
      ∏ y ∈ S, w y - (1 - s) * if x ∈ S then ∏ y ∈ S, w y else 0 := by
    intro S
    by_cases hx : x ∈ S
    · rw [prod_update_of_mem hx, ite_eq_left hx, ← mul_prod_erase S w hx, sdiff_singleton_eq_erase]
      ring
    · rw [prod_update_of_notMem hx, ite_eq_right hx, mul_zero, sub_zero]
  simp only [indepSum, indepSumAt, key, sum_sub_distrib, ← mul_sum]
  rw [← sum_filter, filter_filter]

open scoped Classical in
/-- An independent set of `n` vertices that avoids `x` and its neighbours can be extended by `x`. -/
theorem mul_indepSum_le (hq : ∀ y, 0 ≤ q y) (hp : ∀ y, 0 ≤ p y) (hpq : ∀ y, p y ≤ q y) (x : V)
    (hx : p x = 0) (hN : ∀ y, G.Adj x y → p y = 0) :
    q x * indepSum G n p ≤ indepSumAt G (n + 1) q x := by
  have vanish : ∀ S : Finset V, G.IsNIndepSet n S ∧ ¬(x ∉ S ∧ ∀ y ∈ S, ¬G.Adj x y) →
      ∏ y ∈ S, p y = 0 := by
    rintro S ⟨-, h⟩
    by_cases hxS : x ∈ S
    · exact prod_eq_zero hxS hx
    · push Not at h
      obtain ⟨y, hy, hxy⟩ := h hxS
      exact prod_eq_zero hy (hN y hxy)
  have split : indepSum G n p =
      ∑ S : Finset V with G.IsNIndepSet n S ∧ x ∉ S ∧ ∀ y ∈ S, ¬G.Adj x y, ∏ y ∈ S, p y := by
    rw [indepSum, ← filter_filter]
    refine (sum_filter_of_ne fun S hS h => ?_).symm
    by_contra hc
    exact h (vanish S ⟨(mem_filter.1 hS).2, hc⟩)
  rw [split, mul_sum, indepSumAt]
  calc ∑ S : Finset V with G.IsNIndepSet n S ∧ x ∉ S ∧ ∀ y ∈ S, ¬G.Adj x y, q x * ∏ y ∈ S, p y
      ≤ ∑ S : Finset V with G.IsNIndepSet n S ∧ x ∉ S ∧ ∀ y ∈ S, ¬G.Adj x y,
          ∏ y ∈ insert x S, q y := by
        refine sum_le_sum fun S hS => ?_
        rw [prod_insert (mem_filter.1 hS).2.2.1]
        exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun y _ => hp y) fun y _ => hpq y) (hq x)
    _ = ∑ T ∈ ({S : Finset V | G.IsNIndepSet n S ∧ x ∉ S ∧ ∀ y ∈ S, ¬G.Adj x y} :
          Finset (Finset V)).image (insert x), ∏ y ∈ T, q y := by
        rw [sum_image fun S hS T hT h => ?_]
        rw [← erase_insert (mem_filter.1 hS).2.2.1, h, erase_insert (mem_filter.1 hT).2.2.1]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
          fun _ _ _ => prod_nonneg fun y _ => hq y
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
        obtain ⟨-, hS, hxS, hadj⟩ := mem_filter.1 hS
        refine mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, mem_insert_self x S⟩
        · have : Std.Symm fun v w => ¬G.Adj v w := ⟨fun a b h h' => h h'.symm⟩
          rw [coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert_of_symm]
          exact ⟨hS.isIndepSet, fun y hy _ => hadj y hy⟩
        · rw [card_insert_of_notMem hxS, hS.card_eq]

/-- A linear function `1 - θ (1 - s)` that stays above `s ^ p` on an interval ending at `s = 1` has
slope `θ ≤ p` there. -/
theorem slope_le {θ c : ℝ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hθ : θ ≤ 1) (hc : c < 1)
    (h : ∀ s, 0 < s → c ≤ s → s ≤ 1 → s ^ p ≤ 1 - (1 - s) * θ) : θ ≤ p := by
  by_contra! hlt
  obtain ⟨t, ht, htc, htp⟩ : ∃ t : ℝ, 0 < t ∧ c * (1 + t) ≤ 1 ∧ p * (1 - θ) * t < θ - p := by
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), c * (1 + t) < 1 := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using hc
    have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), p * (1 - θ) * t < θ - p := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using hlt
    obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨t, h3, h1.le, h2⟩
  have pos : 0 < 1 + t := by linarith
  have hs := h (1 + t)⁻¹ (inv_pos.2 pos) (by rwa [← one_div, le_div_iff₀ pos])
    (inv_le_one_of_one_le₀ (by linarith))
  have bern := rpow_one_add_le_one_add_mul_self (s := t) (by linarith) hp hp1
  rw [Real.inv_rpow pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos pos p)] at hs
  have pos' : 0 ≤ 1 - (1 - (1 + t)⁻¹) * θ := by
    have : 0 ≤ 1 - (1 + t)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
    nlinarith [inv_pos.2 pos]
  have hs := hs.trans (mul_le_mul_of_nonneg_left bern pos')
  have e : (1 - (1 - (1 + t)⁻¹) * θ) * (1 + p * t) * (1 + t) =
      (1 + (1 - θ) * t) * (1 + p * t) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_right hs pos.le
  rw [e] at this
  nlinarith [mul_lt_mul_of_pos_right htp ht]

open scoped Classical in
/-- If lowering the value `u x` does not lower the quotient `i_n(p u) / ∏ u ^ p`, then a random
independent set with weights `p u` contains `x` with probability at most `p x`. -/
theorem indepSumAt_le (hp : ∀ y, 0 ≤ p y) (hu : ∀ y, 0 < u y) (x : V) (hx : p x ≤ 1) {c : ℝ}
    (hc : c < 1) (min : ∀ s, 0 < s → c ≤ s → s ≤ 1 →
      indepSum G n (fun y => p y * u y) / ∏ y, u y ^ p y ≤
        indepSum G n (fun y => p y * Function.update u x (s * u x) y) /
          ∏ y, Function.update u x (s * u x) y ^ p y) :
    indepSumAt G n (fun y => p y * u y) x ≤ p x * indepSum G n (fun y => p y * u y) := by
  set w : V → ℝ := fun y => p y * u y with hw
  have w0 : ∀ y, 0 ≤ w y := fun y => mul_nonneg (hp y) (hu y).le
  have at_le : indepSumAt G n w x ≤ indepSum G n w := by
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => prod_nonneg fun y _ => w0 y
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1⟩
  have at0 := indepSumAt_nonneg (G := G) (n := n) w0 x
  obtain I0 | I0 := (indepSum_nonneg (G := G) (n := n) w0).eq_or_lt
  · rw [← I0] at at_le ⊢
    simpa using at_le
  have P0 : 0 < ∏ y, u y ^ p y := prod_pos fun y _ => Real.rpow_pos_of_pos (hu y) _
  rw [← div_le_iff₀ I0]
  refine slope_le (hp x) hx ((div_le_one I0).2 at_le) hc fun s hs hcs hs1 => ?_
  have hw' : (fun y => p y * Function.update u x (s * u x) y) =
      Function.update w x (s * w x) := by
    funext y
    by_cases h : y = x
    · subst h
      simp only [Function.update_self, hw]
      ring
    · simp [h, hw]
  have hP : ∏ y, Function.update u x (s * u x) y ^ p y = s ^ p x * ∏ y, u y ^ p y := by
    rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ (fun y => u y ^ p y)
      (mem_univ x), Function.update_self, Real.mul_rpow hs.le (hu x).le, mul_assoc]
    congr 2
    exact prod_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]
  have h := min s hs hcs hs1
  rw [hw', hP, indepSum_update, div_le_div_iff₀ P0 (mul_pos (Real.rpow_pos_of_pos hs _) P0)] at h
  have h : indepSum G n w * s ^ p x ≤ indepSum G n w - (1 - s) * indepSumAt G n w x :=
    le_of_mul_le_mul_right (by linarith) P0
  calc s ^ p x ≤ (indepSum G n w - (1 - s) * indepSumAt G n w x) / indepSum G n w := by
        rw [le_div_iff₀ I0]
        linarith
    _ = 1 - (1 - s) * (indepSumAt G n w x / indepSum G n w) := by
        field_simp

theorem LightNeighbourhoods.mono (h : LightNeighbourhoods G q) (hpq : ∀ x, p x ≤ q x) :
    LightNeighbourhoods G p := fun x =>
  (add_le_add (hpq x) (sum_le_sum fun y _ => hpq y)).trans (h x)

open scoped Classical in
/-- Weights of total `n + 1` can be lowered to total `n` such that `x` and its neighbours get
weight `0`. -/
theorem exists_reduced_weight (hq : ∀ y, 0 ≤ q y) (total : ∑ y, q y = n + 1)
    (light : LightNeighbourhoods G q) (x : V) :
    ∃ p : V → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, p y ≤ q y) ∧ ∑ y, p y = n ∧ p x = 0 ∧
      ∀ y, G.Adj x y → p y = 0 := by
  let A : ℝ := ∑ y with ¬(y = x ∨ G.Adj x y), q y
  have split : ∑ y with y = x ∨ G.Adj x y, q y = q x + ∑ y with G.Adj x y, q y := by
    rw [filter_or, sum_union, sum_filter (fun y => y = x)]
    · simp
    · exact disjoint_filter.2 fun y _ h => h ▸ G.loopless.irrefl x
  have hA : (n : ℝ) ≤ A := by
    have := sum_filter_add_sum_filter_not univ (fun y => y = x ∨ G.Adj x y) q
    have := light x
    simp only [A]
    linarith
  have hA0 : 0 ≤ A := (Nat.cast_nonneg n).trans hA
  have ratio : (n : ℝ) / A ≤ 1 := div_le_one_of_le₀ hA hA0
  refine ⟨fun y => if y = x ∨ G.Adj x y then 0 else n / A * q y, fun y => ?_, fun y => ?_, ?_, ?_,
    fun y hy => ?_⟩
  · dsimp only
    split_ifs
    exacts [le_rfl, mul_nonneg (by positivity) (hq y)]
  · dsimp only
    split_ifs
    exacts [hq y, mul_le_of_le_one_left (hq y) ratio]
  · rw [sum_ite, sum_const_zero, zero_add, ← mul_sum]
    obtain h | h := hA0.eq_or_lt
    · have : (n : ℝ) = 0 := le_antisymm (hA.trans h.ge) (Nat.cast_nonneg n)
      rw [this, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h.ne'
  · simp
  · simp [hy]

/-- Passing from `q` to `p` removes weight `1`. If `u x` is the largest value of `u`, this divides
`∏ u ^ q` by at most `u x`. -/
theorem prod_rpow_le_mul (hpq : ∀ y, p y ≤ q y) (total : ∑ y, q y = n + 1)
    (total' : ∑ y, p y = n) (hu : ∀ y, 0 < u y) {x : V} (hx : ∀ y, 0 < q y → u y ≤ u x)
    (hp : ∀ y, 0 ≤ p y) : ∏ y, u y ^ q y ≤ u x * ∏ y, u y ^ p y := by
  have h : u x = ∏ y, u x ^ (q y - p y) := by
    rw [← Real.rpow_sum_of_pos (hu x), sum_sub_distrib, total, total', add_sub_cancel_left,
      Real.rpow_one]
  rw [h, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun y _ => (Real.rpow_pos_of_pos (hu y) _).le) fun y _ => ?_
  obtain h0 | h0 := ((hp y).trans (hpq y)).eq_or_lt
  · have : p y = 0 := le_antisymm (h0 ▸ hpq y) (hp y)
    simp [← h0, this]
  · calc u y ^ q y = u y ^ (q y - p y) * u y ^ p y := by
          rw [← Real.rpow_add (hu y), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hu y).le (hx y h0) (sub_nonneg.2 (hpq y)))
          (Real.rpow_pos_of_pos (hu y) _).le

theorem continuousOn_quotient (G : SimpleGraph V) (n : ℕ) (q : V → ℝ) :
    ContinuousOn (fun u : V → ℝ => indepSum G n (fun y => q y * u y) / ∏ y, u y ^ q y)
      {u | ∀ y, 0 < u y} := by
  refine ContinuousOn.div ?_ ?_ fun u hu =>
    (prod_pos fun y _ => Real.rpow_pos_of_pos (hu y) _).ne'
  · unfold indepSum
    fun_prop
  · refine continuousOn_finsetProd _ fun y _ => ?_
    exact (continuous_apply y).continuousOn.rpow_const fun u hu => .inl (hu y).ne'

/-- The capacity bound for weights `w = q u` with `u > 0`. -/
theorem prod_rpow_le_indepSum (n : ℕ) : ∀ {q : V → ℝ}, (∀ y, 0 ≤ q y) → ∑ y, q y = n →
    LightNeighbourhoods G q → ∀ {u : V → ℝ}, (∀ y, 0 < u y) →
      ∏ y, u y ^ q y ≤ indepSum G n fun y => q y * u y := by
  classical
  induction n with
  | zero =>
    intro q hq total _ u _
    have h0 : ∀ y, q y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg fun y _ => hq y).1 (by simpa using total) y (mem_univ y)
    have : ({S : Finset V | G.IsNIndepSet 0 S} : Finset (Finset V)) = {∅} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => card_eq_zero.1 h.card_eq, fun h => h ▸ ⟨by simp, rfl⟩⟩
    simp [indepSum, this, h0]
  | succ n ih =>
    intro q hq total light u₀ hu₀
    push_cast at total
    have q_le_one : ∀ y, q y ≤ 1 := fun y =>
      (le_add_of_nonneg_right (sum_nonneg fun z _ => hq z)).trans (light y)
    have support : ∃ y, 0 < q y := by
      by_contra! h
      have := sum_nonpos fun y (_ : y ∈ univ) => h y
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    obtain ⟨y₀, hy₀⟩ := support
    obtain ⟨z, -, hz⟩ := exists_min_image univ u₀ ⟨y₀, mem_univ _⟩
    -- the minimiser `u` in the box
    obtain ⟨u, ⟨lower, upper⟩, min⟩ :=
      (isCompact_Icc (a := fun _ : V => u₀ z) (b := u₀)).exists_isMinOn
      ⟨u₀, fun y => hz y (mem_univ y), le_rfl⟩
      ((continuousOn_quotient G (n + 1) q).mono fun u hu y => (hu₀ z).trans_le (hu.1 y))
    have hu : ∀ y, 0 < u y := fun y => (hu₀ z).trans_le (lower y)
    set w : V → ℝ := fun y => q y * u y with hw
    have w0 : ∀ y, 0 ≤ w y := fun y => mul_nonneg (hq y) (hu y).le
    -- a vertex with the largest value `u x` and small probability
    obtain ⟨x, hqx, hmax, hprob⟩ : ∃ x, 0 < q x ∧ (∀ y, 0 < q y → u y ≤ u x) ∧
        indepSumAt G (n + 1) w x ≤ q x * indepSum G (n + 1) w := by
      obtain ⟨x, hx, hmax⟩ := exists_max_image ({y | 0 < q y} : Finset V) u
        ⟨y₀, by simpa using hy₀⟩
      have hmax : ∀ y, 0 < q y → u y ≤ u x := fun y hy => hmax y (by simpa using hy)
      have hqx : 0 < q x := by simpa using hx
      obtain h | h := (lower x).lt_or_eq
      · refine ⟨x, hqx, hmax, indepSumAt_le hq hu x (q_le_one x) (c := u₀ z / u x)
          ((div_lt_one (hu x)).2 h) fun s hs hcs hs1 => min ⟨fun y => ?_, fun y => ?_⟩⟩
        · by_cases hy : y = x
          · subst hy
            simpa using (div_le_iff₀ (hu y)).1 hcs
          · simpa [hy] using lower y
        · by_cases hy : y = x
          · subst hy
            simpa using (mul_le_of_le_one_left (hu y).le hs1).trans (upper y)
          · simpa [hy] using upper y
      · -- all values are equal, and the probabilities have the same sum as the weights `q`
        have equal : ∑ y, indepSumAt G (n + 1) w y ≤ ∑ y, q y * indepSum G (n + 1) w := by
          rw [sum_indepSumAt, ← sum_mul, total]
          push_cast
          exact le_rfl
        by_contra! H
        refine equal.not_gt (sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ x, H x hqx hmax⟩)
        obtain h0 | h0 := (hq y).eq_or_lt
        · rw [← h0, zero_mul]
          exact indepSumAt_nonneg w0 y
        · exact (H y h0 fun y' hy' => (hmax y' hy').trans (h ▸ lower y)).le
    -- the induction step
    obtain ⟨p, hp, hpq, total', hpx, hpN⟩ := exists_reduced_weight hq total light x
    have step : u x * indepSum G n (fun y => p y * u y) ≤ indepSum G (n + 1) w := by
      have h := mul_indepSum_le (G := G) (n := n) (q := w) (p := fun y => p y * u y) w0
        (fun y => mul_nonneg (hp y) (hu y).le)
        (fun y => mul_le_mul_of_nonneg_right (hpq y) (hu y).le) x (by simp [hpx])
        fun y hy => by simp [hpN y hy]
      refine le_of_mul_le_mul_left ?_ hqx
      rw [← mul_assoc]
      exact h.trans hprob
    have bound : ∏ y, u y ^ q y ≤ indepSum G (n + 1) w :=
      (prod_rpow_le_mul hpq total total' hu hmax hp).trans <|
        (mul_le_mul_of_nonneg_left (ih hp total' (light.mono hpq) hu) (hu x).le).trans step
    have P : ∀ {v : V → ℝ}, (∀ y, 0 < v y) → 0 < ∏ y, v y ^ q y := fun hv =>
      prod_pos fun y _ => Real.rpow_pos_of_pos (hv y) _
    exact (one_le_div (P hu₀)).1 (((one_le_div (P hu)).2 bound).trans
      (min ⟨fun y => hz y (mem_univ y), le_rfl⟩))

/-- **Capacity form of the greedy bound.** If the weights `q ≥ 0` have integer total `n` and every
vertex together with its neighbours has weight at most `1`, then
`i_n(w) ≥ ∏ (w x / q x) ^ q x` for all `w ≥ 0`. A factor with `q x = 0` is `1`. -/
theorem prod_div_rpow_le_indepSum (hq : ∀ y, 0 ≤ q y) (total : ∑ y, q y = n)
    (light : LightNeighbourhoods G q) (hw : ∀ y, 0 ≤ w y) :
    ∏ y, (w y / q y) ^ q y ≤ indepSum G n w := by
  classical
  by_cases h : ∃ y, 0 < q y ∧ w y = 0
  · obtain ⟨y, hy, hwy⟩ := h
    rw [prod_eq_zero (mem_univ y) (by rw [hwy, zero_div, Real.zero_rpow hy.ne'])]
    exact indepSum_nonneg hw
  push Not at h
  let u : V → ℝ := fun y => if 0 < q y then w y / q y else 1
  have hu : ∀ y, 0 < u y := fun y => by
    by_cases hy : 0 < q y
    · simpa [u, hy] using div_pos ((hw y).lt_of_ne' (h y hy)) hy
    · simp [u, hy]
  calc ∏ y, (w y / q y) ^ q y = ∏ y, u y ^ q y := by
        refine prod_congr rfl fun y _ => ?_
        by_cases hy : 0 < q y
        · simp [u, hy]
        · simp [le_antisymm (not_lt.1 hy) (hq y)]
    _ ≤ indepSum G n fun y => q y * u y := prod_rpow_le_indepSum n hq total light hu
    _ ≤ indepSum G n w := by
        refine indepSum_mono (fun y => mul_nonneg (hq y) (hu y).le) fun y => ?_
        by_cases hy : 0 < q y
        · simp [u, hy, mul_div_cancel₀ _ hy.ne']
        · simpa [le_antisymm (not_lt.1 hy) (hq y)] using hw y

end EqualRows
