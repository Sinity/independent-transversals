import Forests

/-!
# One law with all energy bounds, for label graphs whose row graph is a forest

Every row `i : I` has `2d` labels, `G` is the conflict graph on the labels `I × Fin (2d)`. Conflicts
join different rows, and every label has at most `d` conflicts. If the graph on the rows is a
forest, one probability law `P` on the independent transversals satisfies
`d^|S| ∑_y P(z_S = y)² ≤ 1/2` for all nonempty sets `S` of rows at once (`forest_law`). In
particular at least `2 d^|S|` words on `S` extend to an independent transversal
(`card_restrictions`, `card_transversals`). `mass_law` is the same for rows with arbitrary masses.
`forest_law_weighted` and `forest_law_mass` add weights that use the free capacity of the labels.
-/

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

/-- `P(z_T = y)` -/
def marginal {I L : Type*} [Fintype I] [Fintype L] (P : (I → L) → ℝ) (T : Finset I) (y : T → L) :
    ℝ := ∑ z, if (fun i : T => z i) = y then P z else 0

lemma sum_marginal {I L : Type*} [Fintype I] [Fintype L] (P : (I → L) → ℝ) (T : Finset I)
    (g : (T → L) → ℝ) : ∑ y, marginal P T y * g y = ∑ z, P z * g (fun i => z i) := by
  unfold marginal
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun i : T => z i)]
  · simp
  · intro y _ hy
    exact ite_eq_right (Ne.symm hy)
  · exact fun h => absurd (mem_univ _) h

namespace Sys
variable {I L : Type*} [Fintype I] [Fintype L] (S : Sys I L)

/-- Fixing the rows in `T` costs their weight. -/
lemma E_pin (T : Finset I) (y : I → L) : ∀ F : (I → L) → ℝ,
    S.E (fun z => if ∀ i ∈ T, z i = y i then F z else 0)
      = (∏ i ∈ T, S.α i (y i)) * S.M T F y := by
  induction T using Finset.induction_on with
  | empty => intro F; simp [M]
  | @insert l R hl ih =>
    intro F
    rw [S.E_update l]
    have e : ∀ z : I → L, (∑ x, S.α l x *
        (if ∀ i ∈ insert l R, update z l x i = y i then F (update z l x) else 0))
        = S.α l (y l) * (if ∀ i ∈ R, z i = y i then F (update z l (y l)) else 0) := by
      intro z
      have hiff : (∀ i ∈ insert l R, update z l (y l) i = y i) ↔ ∀ i ∈ R, z i = y i := by
        constructor
        · intro h i hi
          have hil : i ≠ l := fun h' => hl (h' ▸ hi)
          have h1 := h i (mem_insert_of_mem hi)
          rwa [update_of_ne hil] at h1
        · intro h i hi
          by_cases hil : i = l
          · rw [hil, update_self]
          · rw [update_of_ne hil]
            exact h i ((mem_insert.1 hi).resolve_left hil)
      rw [sum_eq_single (y l)]
      · simp only [hiff]
      · intro x _ hx
        have hn : ¬ ∀ i ∈ insert l R, update z l x i = y i := fun h => by
          have h1 := h l (mem_insert_self _ _)
          rw [update_self] at h1
          exact hx h1
        rw [ite_eq_right hn, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    simp only [e]
    have e2 : S.M (insert l R) F y = S.M R (fun z => F (update z l (y l))) y := by
      unfold M; congr 1; funext z
      change F ((insert l R).piecewise y z) = F (update (R.piecewise y z) l (y l))
      rw [piecewise_insert]
    rw [S.E_smul, ih, prod_insert hl, e2, mul_assoc]

/-- Averaging against a function of the rows in `T`. -/
lemma E_tower (T : Finset I) (F : (I → L) → ℝ) {g : (I → L) → ℝ} (hg : Dep T g) :
    S.E (fun y => S.M T F y * g y) = S.E fun y => F y * g y := by
  have inv : Function.Involutive
      (fun q : (I → L) × (I → L) => (T.piecewise q.1 q.2, T.piecewise q.2 q.1)) := by
    rintro ⟨y, z⟩
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases h : i ∈ T <;> simp [h]
  have h := Equiv.sum_comp inv.toPerm
    (fun q : (I → L) × (I → L) => S.wt q.1 * S.wt q.2 * (F q.1 * g q.1))
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type] at h
  have hw : ∀ y z, S.wt (T.piecewise y z) * S.wt (T.piecewise z y) = S.wt y * S.wt z := by
    intro y z
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ T
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h]
    · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h, mul_comm]
  have hg' : ∀ y z, g (T.piecewise y z) = g y := fun y z =>
    hg _ _ fun i hi => piecewise_eq_of_mem _ _ _ hi
  simp only [hw, hg'] at h
  calc S.E (fun y => S.M T F y * g y)
      = ∑ y, ∑ z, S.wt y * S.wt z * (F (T.piecewise y z) * g y) := by
        change ∑ y, S.wt y * ((∑ z, S.wt z * F (T.piecewise y z)) * g y) = _
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun z _ => by ring
    _ = ∑ y, ∑ z, S.wt y * S.wt z * (F y * g y) := h
    _ = S.E fun y => F y * g y := by
        unfold E
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, ← mul_sum, S.wt_sum, mul_one]

/-- the law with density `F` -/
def law (F : (I → L) → ℝ) (z : I → L) : ℝ := S.wt z * F z

lemma marginal_law (F : (I → L) → ℝ) (T : Finset I) (y : I → L) :
    marginal (S.law F) T (fun i => y i) = (∏ i ∈ T, S.α i (y i)) * S.M T F y := by
  rw [← S.E_pin]
  unfold marginal law E
  refine sum_congr rfl fun z _ => ?_
  beta_reduce
  have h : ((fun i : T => z i) = fun i : T => y i) ↔ ∀ i ∈ T, z i = y i :=
    ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩
  by_cases h1 : ∀ i ∈ T, z i = y i
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1]
  · rw [ite_eq_right fun h' => h1 (h.1 h'), ite_eq_right h1, mul_zero]

/-- `en` in terms of marginals -/
lemma energy_eq (F : (I → L) → ℝ) (T : Finset I) (w : I → L → ℝ) :
    ∑ y : T → L, marginal (S.law F) T y ^ 2 * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)
      = 2 ^ T.card * S.en T F w := by
  have e1 : ∑ y : T → L, marginal (S.law F) T y ^ 2 * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)
      = ∑ z, S.law F z * (marginal (S.law F) T (fun i => z i) * (∏ i ∈ T, w i (z i))
          / ∏ i ∈ T, S.α i (z i)) := by
    refine Eq.trans (sum_congr rfl fun y _ => ?_) ((sum_marginal (S.law F) T fun y =>
      marginal (S.law F) T y * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)).trans
      (sum_congr rfl fun z _ => ?_))
    · change marginal (S.law F) T y ^ 2 * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)
        = marginal (S.law F) T y
          * (marginal (S.law F) T y * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i))
      ring
    · have h1 : ∏ i : T, w i (z i) = ∏ i ∈ T, w i (z i) := prod_coe_sort T fun i => w i (z i)
      have h2 : ∏ i : T, S.α i (z i) = ∏ i ∈ T, S.α i (z i) :=
        prod_coe_sort T fun i => S.α i (z i)
      change S.law F z * (marginal (S.law F) T (fun i => z i) * (∏ i : T, w i (z i))
          / ∏ i : T, S.α i (z i)) = _
      rw [h1, h2]
  have e2 : ∀ z : I → L, S.law F z * (marginal (S.law F) T (fun i => z i)
        * (∏ i ∈ T, w i (z i)) / ∏ i ∈ T, S.α i (z i))
      = S.wt z * (F z * (S.M T F z * ∏ i ∈ T, w i (z i))) := by
    intro z
    rw [S.marginal_law]
    unfold law
    by_cases h : ∏ i ∈ T, S.α i (z i) = 0
    · have hz : S.wt z = 0 := by
        obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.1 h
        exact prod_eq_zero (mem_univ i) hi
      rw [hz]; simp
    · have e : (∏ i ∈ T, S.α i (z i)) * S.M T F z * (∏ i ∈ T, w i (z i))
          / ∏ i ∈ T, S.α i (z i) = S.M T F z * ∏ i ∈ T, w i (z i) := by
        rw [mul_assoc, mul_div_cancel_left₀ _ h]
      rw [e]; ring
  have dep : Dep T (fun z => S.M T F z * ∏ i ∈ T, w i (z i)) := by
    intro z z' h
    have h1 : S.M T F z = S.M T F z' := by
      unfold M; congr 1; funext v; congr 1; funext i
      by_cases hi : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi, h i hi]
      · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]
    have h2 : ∏ i ∈ T, w i (z i) = ∏ i ∈ T, w i (z' i) :=
      prod_congr rfl fun i hi => by rw [h i hi]
    change S.M T F z * ∏ i ∈ T, w i (z i) = S.M T F z' * ∏ i ∈ T, w i (z' i)
    rw [h1, h2]
  have e4 : S.E (fun y => S.M T F y ^ 2 * ∏ r ∈ T, w r (y r))
      = S.E fun y => F y * (S.M T F y * ∏ i ∈ T, w i (y i)) := by
    refine Eq.trans ?_ (S.E_tower T F dep)
    congr 1; funext y
    change S.M T F y ^ 2 * ∏ r ∈ T, w r (y r) = S.M T F y * (S.M T F y * ∏ i ∈ T, w i (y i))
    ring
  have hp : (2 : ℝ) ^ T.card * (1 / 2) ^ T.card = 1 := by
    rw [← mul_pow]; norm_num
  calc _ = _ := e1
    _ = ∑ z, S.wt z * (F z * (S.M T F z * ∏ i ∈ T, w i (z i))) := sum_congr rfl fun z _ => e2 z
    _ = S.E fun y => S.M T F y ^ 2 * ∏ r ∈ T, w r (y r) := e4.symm
    _ = _ := by unfold en; rw [← mul_assoc, hp, one_mul]

lemma E_eq_one {F : (I → L) → ℝ} {i : I} (h : ∀ y, S.M {i} F y = 1) (y : I → L) : S.E F = 1 := by
  have h1 := S.M_split (R := ∅) (p := i) (notMem_empty i) F y
  rw [insert_empty_eq] at h1
  simp only [h, mul_one, S.α1] at h1
  rw [← h1]
  unfold M; congr 1

end Sys

/-! ### Rows with arbitrary masses -/

/-- **The law of a row forest.** The rows have the weights `S.α i` of sum one, and a label is in
conflict with at most half of the total weight of the other rows (`S.load`). `S.free univ i a` is
the rest of this half. One law `P` is good for all sets `T` of rows and all weights `w` of two
classes. In the first class `w ≤ 2/(2-free)`, with mean at most one. In the second class
`w ≤ W(2 free)`, `W(t) = 1 + 0.323 t + 0.064 t²`, without a condition on the mean. -/
theorem forest_law_mass {I L : Type*} [Fintype I] [Fintype L] (S : Sys I L)
    (forest : S.rowGraph.IsAcyclic) :
    ∃ P : (I → L) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≤ 4 ^ Fintype.card I * ∏ i, S.α i (z i)) ∧
      (∀ z, P z ≠ 0 → ∀ i j, ¬ S.C i (z i) j (z j)) ∧
      (∀ i a, ∑ z, (if z i = a then P z else 0) = S.α i a) ∧
      (∀ T : Finset I, T.Nonempty → ∀ w : I → L → ℝ,
        (∀ i ∈ T, (∀ a, 0 ≤ w i a ∧ w i a * (2 - S.free univ i a) ≤ 2) ∧
          ∑ a, S.α i a * w i a ≤ 1) →
        ∑ y : T → L, marginal P T y ^ 2 * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)
          ≤ 2 ^ T.card * (1 / 2)) ∧
      (∀ T : Finset I, T.Nonempty → ∀ w : I → L → ℝ,
        (∀ i ∈ T, ∀ a, 0 ≤ w i a ∧ w i a ≤ Wt (2 * S.free univ i a)) →
        ∑ y : T → L, marginal P T y ^ 2 * (∏ i : T, w i (y i)) / ∏ i : T, S.α i (y i)
          ≤ 2 ^ T.card * (1387 / 2000)) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => by simp, fun _ _ i => hI.elim i,
      fun i => hI.elim i, fun _ hS => hI.elim hS.choose, fun _ hS => hI.elim hS.choose⟩
  have hL : Nonempty L := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := S.α1 (Classical.arbitrary I)
    simp at h1
  obtain ⟨F, -, F0, F1, ind, mar, hA, hB⟩ :=
    acyclic_law S univ univ_nonempty (forest.induce _)
  refine ⟨S.law F, fun z => mul_nonneg (S.wt0 z) (F0 z),
    S.E_eq_one (mar (Classical.arbitrary I) (mem_univ _)) (fun _ => Classical.arbitrary L),
    fun z => ?_,
    fun z hz i j => ind z (right_ne_zero_of_mul hz) i (mem_univ i) j (mem_univ j),
    fun i a => ?_, fun T hT w hw => ?_, fun T hT w hw => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (F1 z) (S.wt0 z)
    calc S.law F z ≤ S.wt z * 4 ^ (univ : Finset I).card := h
      _ = _ := mul_comm _ _
  · have h := S.E_pin {i} (fun _ => a) F
    rw [prod_singleton, mar i (mem_univ i), mul_one] at h
    refine Eq.trans (sum_congr rfl fun z _ => ?_) h
    by_cases h1 : z i = a <;> simp [h1, Sys.law]
  · rw [S.energy_eq F T w]
    exact mul_le_mul_of_nonneg_left (hA T (subset_univ T) hT w fun r hr =>
      ⟨fun x => ((hw r hr).1 x).1, fun x => ((hw r hr).1 x).2, (hw r hr).2⟩) (by positivity)
  · rw [S.energy_eq F T w]
    exact mul_le_mul_of_nonneg_left (hB T (subset_univ T) hT w fun r hr x =>
      ⟨S.free0 _ _ _, hw r hr x⟩) (by positivity)

/-- The bound without weights: `∑_y P(z_T = y)² / α_T(y) ≤ 2^(|T|-1)` for all nonempty `T`. -/
theorem mass_law {I L : Type*} [Fintype I] [Fintype L] (S : Sys I L)
    (forest : S.rowGraph.IsAcyclic) :
    ∃ P : (I → L) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≠ 0 → ∀ i j, ¬ S.C i (z i) j (z j)) ∧
      (∀ i a, ∑ z, (if z i = a then P z else 0) = S.α i a) ∧
      ∀ T : Finset I, T.Nonempty →
        ∑ y : T → L, marginal P T y ^ 2 / ∏ i : T, S.α i (y i) ≤ 2 ^ T.card * (1 / 2) := by
  obtain ⟨P, h0, h1, -, h2, h3, h4, -⟩ := forest_law_mass S forest
  refine ⟨P, h0, h1, h2, h3, fun T hT => ?_⟩
  have hw : ∀ i ∈ T, (∀ a : L, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) * (2 - S.free univ i a) ≤ 2) ∧
      ∑ a, S.α i a * 1 ≤ 1 := fun i _ => ⟨fun a => ⟨zero_le_one, by linarith [S.free0 univ i a]⟩, by
        simp only [mul_one]; exact (S.α1 i).le⟩
  have h := h4 T hT (fun _ _ => 1) hw
  simp only [prod_const_one, mul_one] at h
  exact h

/-! ### Label graphs -/

variable {I : Type*} {d : ℕ}

/-- Two rows are joined if some of their labels are adjacent. -/
def rowsOf (G : SimpleGraph (I × Fin (2 * d))) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ a b, G.Adj (i, a) (j, b)
  symm := ⟨fun _ _ ⟨h, a, b, hab⟩ => ⟨h.symm, b, a, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype I]

lemma load_eq (G : SimpleGraph (I × Fin (2 * d))) (v : I × Fin (2 * d)) (c : ℝ) :
    ∑ j, ∑ y : Fin (2 * d), c * (if G.Adj v (j, y) then 1 else 0)
      = c * (G.neighborSet v).ncard := by
  have h1 : G.neighborSet v = ((univ.filter fun w => G.Adj v w : Finset _) : Set _) := by
    ext w; simp
  calc _ = ∑ w : I × Fin (2 * d), c * (if G.Adj v w then (1 : ℝ) else 0) :=
        (Fintype.sum_prod_type fun w : I × Fin (2 * d) =>
          c * (if G.Adj v w then (1 : ℝ) else 0)).symm
    _ = c * ((univ.filter fun w => G.Adj v w).card : ℝ) := by rw [← mul_sum, sum_boole]
    _ = _ := by rw [h1, Set.ncard_coe_finset]

/-- the system of a label graph, with equal weights -/
def toSys (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d) :
    Sys I (Fin (2 * d)) where
  α _ _ := 1 / (2 * d)
  α0 _ _ := by positivity
  α1 _ := by
    have h : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hd.ne')
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_one_div_cancel h
  C i x j y := G.Adj (i, x) (j, y)
  symm _ _ _ _ h := h.symm
  irr := rows
  load i x := by
    have h1 : ((G.neighborSet (i, x)).ncard : ℝ) ≤ d := Nat.cast_le.2 (deg _)
    have h2 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    calc _ = 1 / (2 * d : ℝ) * (G.neighborSet (i, x)).ncard := load_eq G (i, x) _
      _ ≤ 1 / (2 * d : ℝ) * d := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp

lemma free_eq (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (i : I) (a : Fin (2 * d)) :
    (toSys hd G rows deg).free univ i a = (1 - (G.neighborSet (i, a)).ncard / d) / 2 := by
  have h2 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  calc _ = 1 / 2 - 1 / (2 * d : ℝ) * (G.neighborSet (i, a)).ncard :=
        congrArg (fun t : ℝ => 1 / 2 - t) (load_eq G (i, a) (1 / (2 * d)))
    _ = _ := by field_simp

/-- Rows of `2d` labels with equal masses. -/
lemma uniform_energy (hd : 0 < d) (T : Finset I) (X : (T → Fin (2 * d)) → ℝ) {c : ℝ}
    (h : ∑ y, X y / ∏ _i : T, (1 / (2 * d) : ℝ) ≤ 2 ^ T.card * c) :
    (d : ℝ) ^ T.card * ∑ y, X y ≤ c := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [← sum_div, prod_const, card_univ, Fintype.card_coe, div_le_iff₀ (by positivity)] at h
  have hp : (2 : ℝ) ^ T.card * (1 / (2 * d)) ^ T.card * d ^ T.card = 1 := by
    have h1 : (2 : ℝ) * (1 / (2 * d)) * d = 1 := by field_simp
    rw [← mul_pow, ← mul_pow, h1, one_pow]
  calc _ ≤ (d : ℝ) ^ T.card * (2 ^ T.card * c * (1 / (2 * d)) ^ T.card) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c := by linear_combination c * hp

/-- **The law of a row forest, with weights**, for `2d` labels per row and at most `d` conflicts of
a label. All sets `S` of rows and all weights are treated by the same law. The first class of
weights has mean at most one, the second one has no condition on the mean. -/
theorem forest_law_weighted (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (forest : (rowsOf G).IsAcyclic) :
    ∃ P : (I → Fin (2 * d)) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≤ 4 ^ Fintype.card I * (1 / (2 * d)) ^ Fintype.card I) ∧
      (∀ z, P z ≠ 0 → ∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧
      (∀ i a, ∑ z, (if z i = a then P z else 0) = 1 / (2 * d)) ∧
      (∀ S : Finset I, S.Nonempty → ∀ w : I → Fin (2 * d) → ℝ,
        (∀ i ∈ S, (∀ a, 0 ≤ w i a ∧ w i a * (3 + (G.neighborSet (i, a)).ncard / d) ≤ 4) ∧
          ∑ a, w i a ≤ 2 * d) →
        (d : ℝ) ^ S.card * ∑ y : S → Fin (2 * d), marginal P S y ^ 2 * ∏ i : S, w i (y i)
          ≤ 1 / 2) ∧
      (∀ S : Finset I, S.Nonempty → ∀ w : I → Fin (2 * d) → ℝ,
        (∀ i ∈ S, ∀ a, 0 ≤ w i a ∧ w i a ≤ 1 + 323 / 1000 * (1 - (G.neighborSet (i, a)).ncard / d)
          + 64 / 1000 * (1 - (G.neighborSet (i, a)).ncard / d) ^ 2) →
        (d : ℝ) ^ S.card * ∑ y : S → Fin (2 * d), marginal P S y ^ 2 * ∏ i : S, w i (y i)
          ≤ 1387 / 2000) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hG : (toSys hd G rows deg).rowGraph.IsAcyclic := by
    refine forest.anti ?_
    intro i j h
    have h' : ∃ x y, G.Adj (i, x) (j, y) := h
    obtain ⟨x, y, hxy⟩ := h'
    refine ⟨fun e => ?_, x, y, hxy⟩
    rw [e] at hxy
    exact rows _ _ _ hxy
  have free := free_eq hd G rows deg
  obtain ⟨P, h0, h1, h2, h3, h4, h5, h6⟩ := forest_law_mass (toSys hd G rows deg) hG
  refine ⟨P, h0, h1, fun z => ?_, h3, fun i a => ?_, fun T hT w hw => ?_, fun T hT w hw => ?_⟩
  · have h : P z ≤ 4 ^ Fintype.card I * ∏ _i : I, (1 / (2 * d) : ℝ) := h2 z
    rwa [prod_const, card_univ] at h
  · refine Eq.trans (sum_congr rfl fun z _ => ?_) (h4 i a)
    by_cases h : z i = a <;> simp [h]
  · refine uniform_energy hd T (fun y => marginal P T y ^ 2 * ∏ i : T, w i (y i)) (h5 T hT w
      fun r hr => ⟨fun x => ⟨((hw r hr).1 x).1, ?_⟩, ?_⟩)
    · rw [free]
      linarith [((hw r hr).1 x).2]
    · change ∑ x, 1 / (2 * d : ℝ) * w r x ≤ 1
      rw [← mul_sum]
      calc _ ≤ 1 / (2 * d : ℝ) * (2 * d) := mul_le_mul_of_nonneg_left (hw r hr).2 (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
  · refine uniform_energy hd T (fun y => marginal P T y ^ 2 * ∏ i : T, w i (y i)) (h6 T hT w
      fun r hr x => ⟨(hw r hr x).1, (hw r hr x).2.trans (le_of_eq ?_)⟩)
    rw [free]
    unfold Wt; ring

/-- The constant one is a weight of the first class. -/
lemma one_weight (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ d) (i : I) :
    (∀ a : Fin (2 * d), 0 ≤ (1 : ℝ) ∧ (1 : ℝ) * (3 + (G.neighborSet (i, a)).ncard / d) ≤ 4) ∧
      ∑ _a : Fin (2 * d), (1 : ℝ) ≤ 2 * d := by
  refine ⟨fun a => ⟨zero_le_one, ?_⟩, by simp⟩
  have : ((G.neighborSet (i, a)).ncard : ℝ) / d ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hd)]
    exact Nat.cast_le.2 (deg _)
  linarith

/-- **The law of a row forest.** One law on the independent transversals satisfies the energy bound
for every nonempty set of rows. -/
theorem forest_law (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (forest : (rowsOf G).IsAcyclic) :
    ∃ P : (I → Fin (2 * d)) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≠ 0 → ∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧
      ∀ S : Finset I, S.Nonempty →
        (d : ℝ) ^ S.card * ∑ y : S → Fin (2 * d), marginal P S y ^ 2 ≤ 1 / 2 := by
  obtain ⟨P, h0, h1, -, h2, -, h3, -⟩ := forest_law_weighted hd G rows deg forest
  refine ⟨P, h0, h1, h2, fun S hS => ?_⟩
  have h := h3 S hS (fun _ _ => 1) fun i _ => one_weight hd G deg i
  simp only [prod_const_one, mul_one] at h
  exact h

/-- At least `2 d^|S|` words on `S` extend to an independent transversal. -/
theorem card_restrictions (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (forest : (rowsOf G).IsAcyclic) (S : Finset I) (hS : S.Nonempty) :
    2 * d ^ S.card ≤ {y : S → Fin (2 * d) | ∃ z : I → Fin (2 * d),
      (∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧ ∀ i : S, z i = y i}.ncard := by
  obtain ⟨P, h0, h1, h2, h3⟩ := forest_law hd G rows deg forest
  obtain ⟨X, hX⟩ : ∃ X : Finset (S → Fin (2 * d)), ∀ y, y ∈ X ↔ ∃ z : I → Fin (2 * d),
      (∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧ ∀ i : S, z i = y i :=
    ⟨univ.filter fun y => ∃ z : I → Fin (2 * d),
      (∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧ ∀ i : S, z i = y i, fun y => by simp⟩
  have e : {y : S → Fin (2 * d) | ∃ z : I → Fin (2 * d),
      (∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧ ∀ i : S, z i = y i} = (X : Set _) :=
    Set.ext fun y => (hX y).symm
  rw [e, Set.ncard_coe_finset]
  have s1 : ∑ y : S → Fin (2 * d), marginal P S y = 1 := by
    have h := sum_marginal P S (fun _ => 1)
    simp only [mul_one] at h
    rw [h, h1]
  have s2 : ∑ y ∈ X, marginal P S y = 1 := by
    rw [← s1]
    refine sum_subset (subset_univ X) fun y _ hy => sum_eq_zero fun z _ => ?_
    by_cases h : (fun i : S => z i) = y
    · rw [ite_eq_left h]
      by_contra hz
      exact hy ((hX y).2 ⟨z, h2 z hz, fun i => congrFun h i⟩)
    · exact ite_eq_right h
  have s3 : (∑ y ∈ X, marginal P S y) ^ 2 ≤ X.card * ∑ y ∈ X, marginal P S y ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [s2] at s3
  have s4 : ∑ y ∈ X, marginal P S y ^ 2 ≤ ∑ y, marginal P S y ^ 2 :=
    sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hp : (0 : ℝ) ≤ (d : ℝ) ^ S.card := by positivity
  have c0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have t2 := mul_le_mul_of_nonneg_left (h3 S hS) c0
  have t3 := mul_le_mul_of_nonneg_left (s3.trans (mul_le_mul_of_nonneg_left s4 c0)) hp
  have s6 : (2 * d ^ S.card : ℝ) ≤ X.card := by linarith
  exact_mod_cast s6

/-- There are at least `2 d^n` independent transversals. -/
theorem card_transversals [Nonempty I] (hd : 0 < d) (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (forest : (rowsOf G).IsAcyclic) :
    2 * d ^ Fintype.card I
      ≤ {z : I → Fin (2 * d) | ∀ i j, ¬ G.Adj (i, z i) (j, z j)}.ncard := by
  rw [← Finset.card_univ]
  refine (card_restrictions hd G rows deg forest univ univ_nonempty).trans ?_
  refine Set.ncard_le_ncard_of_injOn (fun y i => y ⟨i, mem_univ i⟩) ?_ ?_ (Set.toFinite _)
  · rintro y ⟨z, hz, hy⟩
    have h : (fun i => y ⟨i, mem_univ i⟩) = z := funext fun i => (hy ⟨i, mem_univ i⟩).symm
    change (fun i => y ⟨i, mem_univ i⟩) ∈ {z : I → Fin (2 * d) | ∀ i j, ¬ G.Adj (i, z i) (j, z j)}
    rw [h]; exact hz
  · intro y _ y' _ h
    funext i
    exact congrFun h i.1

end
end Thick

/-! ### Boundary case: two rows of two labels joined by a perfect matching -/

/-- the matching `(i, a) ~ (j, a)`, `i ≠ j` -/
def Thick.pair : SimpleGraph (Fin 2 × Fin (2 * 1)) where
  Adj v w := v.1 ≠ w.1 ∧ v.2 = w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The hypotheses hold for `pair`, and the bound is `2`. -/
example : 2 * 1 ^ Fintype.card (Fin 2) ≤
    {z : Fin 2 → Fin (2 * 1) | ∀ i j, ¬ Thick.pair.Adj (i, z i) (j, z j)}.ncard := by
  refine Thick.card_transversals one_pos Thick.pair
    (fun i a b h => (show i ≠ i ∧ a = b from h).1 rfl) (fun v => ?_)
    (SimpleGraph.IsAcyclic.of_card_le_two (by simp))
  rw [Set.ncard_le_one (Set.toFinite _)]
  rintro ⟨a, a'⟩ ⟨h1, h2⟩ ⟨b, b'⟩ ⟨h3, h4⟩
  have h5 : a = b := by
    have h1' : v.1.val ≠ a.val := fun e => h1 (Fin.ext e)
    have h3' : v.1.val ≠ b.val := fun e => h3 (Fin.ext e)
    have := v.1.isLt
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by omega)
  exact Prod.ext h5 (h2.symm.trans h4)

/-- `pair` has exactly two independent transversals: the bound is attained. -/
example : (Finset.univ.filter fun z : Fin 2 → Fin (2 * 1) =>
    ∀ i j, ¬ (i ≠ j ∧ z i = z j)).card = 2 := by decide

#print axioms Thick.forest_law_mass
#print axioms Thick.mass_law
#print axioms Thick.forest_law_weighted
#print axioms Thick.forest_law
#print axioms Thick.card_restrictions
#print axioms Thick.card_transversals
