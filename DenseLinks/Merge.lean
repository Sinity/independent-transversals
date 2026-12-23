module

public import DenseLinks.Measured
import DenseLinks.TwoRows
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-!
# Merging two rows

Let `M` and `Q` be rows of a measured graph, and let `f` be the density of a law on `M × Q`
with the masses of the two rows as marginals. Merging `M` into `Q` makes each pair `(m, q)` a
label of row `Q`, with the conflicts of both. To keep one type of labels, the labels of the
other rows are split into copies `(m, v)` as well, and row `M` stays without conflicts.

If the law lives on nonadjacent pairs whose neighbours in the other rows have mass at most
`1/2`, then the result is a measured graph. A random independent transversal of the merged graph
gives one of the original graph: the label of `Q` is a pair, and its first half is the label of
`M`. The information grows by that of the law on the pairs, and the merge removes at least the mass
of the conflicts between `M` and `Q`.
-/

@[expose] public section

namespace DenseLinks

open Finset

namespace MeasuredGraph

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R]

open scoped Classical in
/-- The labels `m` and `q` of the rows `M` and `Q` are not adjacent, and their neighbours in the
other rows have mass at most `1/2`. -/
def Safe (G : MeasuredGraph R V) (M Q : R) (m q : V) : Prop :=
  ¬ G.adj M m Q q ∧ ∑ s, (if s = M ∨ s = Q then 0 else
    ∑ w, G.mass s w * (if G.adj Q q s w ∨ G.adj M m s w then 1 else 0)) ≤ 1 / 2

/-- The density `f` of a law on the pairs of labels of `M` and `Q` with the right marginals. -/
structure IsCoupling (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ) : Prop where
  nonneg : ∀ m q, 0 ≤ f m q
  row : ∀ m, ∑ q, G.mass Q q * f m q = 1
  col : ∀ q, ∑ m, G.mass M m * f m q = 1
  safe : ∀ m q, f m q ≠ 0 → 0 < G.mass M m → 0 < G.mass Q q → G.Safe M Q m q

variable {G : MeasuredGraph R V} {M Q : R} {f : V → V → ℝ}

/-- The masses after merging: `(m, q)` in row `Q` has mass `mass M m * mass Q q * f m q`. -/
def mergeMass (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ) (r : R) (a : V × V) : ℝ :=
  G.mass M a.1 * G.mass r a.2 * (if r = Q then f a.1 a.2 else 1)

/-- The conflicts after merging: `(m, q)` in row `Q` has the conflicts of `m` and of `q`. -/
def mergeAdj (G : MeasuredGraph R V) (M Q : R) (r : R) (a : V × V) (s : R) (b : V × V) : Prop :=
  r ≠ s ∧ r ≠ M ∧ s ≠ M ∧
    (G.adj r a.2 s b.2 ∨ (r = Q ∧ G.adj M a.1 s b.2) ∨ (s = Q ∧ G.adj M b.1 r a.2))

theorem mergeMass_nonneg (hf : G.IsCoupling M Q f) (r : R) (a : V × V) :
    0 ≤ G.mergeMass M Q f r a :=
  mul_nonneg (mul_nonneg (G.mass_nonneg _ _) (G.mass_nonneg _ _))
    (by split_ifs <;> simp [hf.nonneg])

theorem mass_pos_of_mergeMass_pos {r : R} {a : V × V}
    (h : 0 < G.mergeMass M Q f r a) :
    0 < G.mass M a.1 ∧ 0 < G.mass r a.2 ∧ (r = Q → f a.1 a.2 ≠ 0) := by
  refine ⟨(G.mass_nonneg _ _).lt_of_ne' fun h0 ↦ ?_, (G.mass_nonneg _ _).lt_of_ne' fun h0 ↦ ?_,
    fun hr h0 ↦ ?_⟩
  all_goals simp [mergeMass, *] at h

/-- The second coordinate of a label of any row has the old masses. -/
theorem sum_mergeMass_snd (hf : G.IsCoupling M Q f) (r : R) (g : V → ℝ) :
    ∑ a, G.mergeMass M Q f r a * g a.2 = ∑ v, G.mass r v * g v := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  have : ∑ m, G.mass M m * (if r = Q then f m v else 1) = 1 := by
    split_ifs
    · exact hf.col v
    · simpa using G.sum_mass M
  calc _ = G.mass r v * g v * ∑ m, G.mass M m * (if r = Q then f m v else 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ ↦ by simp only [mergeMass]; ring
    _ = _ := by rw [this, mul_one]

/-- The first coordinate of a label of row `Q` has the masses of row `M`. -/
theorem sum_mergeMass_fst (hf : G.IsCoupling M Q f) (g : V → ℝ) :
    ∑ a, G.mergeMass M Q f Q a * g a.1 = ∑ m, G.mass M m * g m := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ ↦ ?_
  calc _ = G.mass M m * g m * ∑ q, G.mass Q q * f m q := by
        rw [mul_sum]
        exact sum_congr rfl fun q _ ↦ by simp only [mergeMass, ite_true]; ring
    _ = _ := by rw [hf.row, mul_one]

omit [DecidableEq R] in
theorem nbrMass_self (r : R) (v : V) : G.nbrMass r v r = 0 :=
  sum_eq_zero fun w _ ↦ by rw [ite_eq_right fun h ↦ G.ne h rfl, mul_zero]

/-- The neighbours of a label in the rows other than `M` and `Q`. -/
private theorem sum_nbrMass_other (hMQ : M ≠ Q) (r : R) (v : V) :
    ∑ s, (if s = M ∨ s = Q then 0 else G.nbrMass r v s)
      = G.degree r v - G.nbrMass r v M - G.nbrMass r v Q := by
  have h : ∀ s, (if s = M ∨ s = Q then 0 else G.nbrMass r v s)
      = G.nbrMass r v s - (if s = M then G.nbrMass r v M else 0)
        - (if s = Q then G.nbrMass r v Q else 0) := by
    intro s
    by_cases hM : s = M
    · subst hM; simp [hMQ]
    by_cases hQ : s = Q
    · subst hQ; simp [hM]
    · simp [hM, hQ]
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, degree]

open scoped Classical in
/-- The common neighbourhood of `m` and `q` outside the rows `M` and `Q`. -/
theorem sum_union_le (hMQ : M ≠ Q) (m q : V) :
    ∑ s, (if s = M ∨ s = Q then 0 else
      ∑ w, G.mass s w * (if G.adj Q q s w ∨ G.adj M m s w then 1 else 0)) ≤
      (G.degree M m - G.nbrMass M m Q) + (G.degree Q q - G.nbrMass Q q M) := by
  have h1 := sum_nbrMass_other (G := G) hMQ M m
  have h2 := sum_nbrMass_other (G := G) hMQ Q q
  rw [nbrMass_self, sub_zero] at h1 h2
  rw [← h1, ← h2, ← sum_add_distrib]
  refine sum_le_sum fun s _ ↦ ?_
  split_ifs
  · simp
  rw [nbrMass, nbrMass, ← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.mass_nonneg s w)
  by_cases h1 : G.adj M m s w <;> by_cases h2 : G.adj Q q s w <;> simp [h1, h2]

/-- An indicator is at most a larger indicator. -/
private theorem ite_le_one_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  split_ifs with h1 h2 <;> first | exact absurd (h h1) h2 | norm_num

open scoped Classical in
/-- The neighbours of a pair after merging. -/
theorem sum_mergeAdj_pair_le (hf : G.IsCoupling M Q f) (a : V × V) :
    ∑ s, ∑ b, G.mergeMass M Q f s b * (if G.mergeAdj M Q Q a s b then 1 else 0) ≤
      ∑ s, (if s = M ∨ s = Q then 0 else
        ∑ w, G.mass s w * (if G.adj Q a.2 s w ∨ G.adj M a.1 s w then 1 else 0)) := by
  refine sum_le_sum fun s _ ↦ ?_
  split_ifs with hs
  · rcases hs with rfl | rfl <;> simp [mergeAdj]
  · push Not at hs
    rw [← sum_mergeMass_snd hf s fun w ↦
      if G.adj Q a.2 s w ∨ G.adj M a.1 s w then (1 : ℝ) else 0]
    refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (mergeMass_nonneg hf s b)
    refine ite_le_one_ite fun h ↦ ?_
    rcases h.2.2.2 with h | h | h
    exacts [.inl h, .inr h.2, absurd h.1 hs.2]

open scoped Classical in
/-- The neighbours of a label of another row after merging. -/
theorem sum_mergeAdj_other_le (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) {r : R} (hrQ : r ≠ Q)
    (a : V × V) :
    ∑ s, ∑ b, G.mergeMass M Q f s b * (if G.mergeAdj M Q r a s b then 1 else 0) ≤
      G.degree r a.2 := by
  have hs : ∀ s, ∑ b, G.mergeMass M Q f s b * (if G.mergeAdj M Q r a s b then 1 else 0)
      ≤ G.nbrMass r a.2 s - (if s = M then G.nbrMass r a.2 M else 0)
        + (if s = Q then G.nbrMass r a.2 M else 0) := by
    intro s
    by_cases hsM : s = M
    · subst hsM
      simp [mergeAdj, hMQ]
    rw [ite_eq_right hsM, sub_zero]
    have h0 : ∀ b, 0 ≤ G.mergeMass M Q f s b := mergeMass_nonneg hf s
    have h1 := sum_mergeMass_snd hf s fun w ↦ if G.adj r a.2 s w then (1 : ℝ) else 0
    by_cases hsQ : s = Q
    · subst hsQ
      have h2 := sum_mergeMass_fst hf fun w ↦ if G.adj r a.2 M w then (1 : ℝ) else 0
      rw [ite_eq_left rfl, nbrMass, nbrMass, ← h1, ← h2, ← sum_add_distrib]
      refine sum_le_sum fun b _ ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h0 b)
      by_cases h : G.mergeAdj M s r a s b
      · rw [ite_eq_left h]
        rcases h.2.2.2 with h | h | h
        · rw [ite_eq_left h]; split_ifs <;> norm_num
        · exact absurd h.1 hrQ
        · rw [ite_eq_left (G.symm h.2)]; split_ifs <;> norm_num
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    · rw [ite_eq_right hsQ, add_zero, nbrMass, ← h1]
      refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (h0 b)
      refine ite_le_one_ite fun h ↦ ?_
      rcases h.2.2.2 with h | h | h
      exacts [h, absurd h.1 hrQ, absurd h.1 hsQ]
  refine (sum_le_sum fun s _ ↦ hs s).trans ?_
  rw [sum_add_distrib, sum_sub_distrib]
  simp [degree]

open scoped Classical in
/-- Merging the row `M` into the row `Q`. -/
noncomputable def merge (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ)
    (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) : MeasuredGraph R (V × V) where
  mass := G.mergeMass M Q f
  adj := G.mergeAdj M Q
  mass_nonneg := mergeMass_nonneg hf
  sum_mass r := by simpa [G.sum_mass] using sum_mergeMass_snd hf r fun _ ↦ 1
  symm := fun ⟨h1, h2, h3, h⟩ ↦ ⟨h1.symm, h3, h2, by
    rcases h with h | h | h
    exacts [.inl (G.symm h), .inr (.inr h), .inr (.inl h)]⟩
  ne := fun h ↦ h.1
  sum_nbr_le := by
    intro r a ha
    obtain ⟨hm, hq, hfa⟩ := mass_pos_of_mergeMass_pos ha
    by_cases hrM : r = M
    · simp [mergeAdj, hrM]
    by_cases hrQ : r = Q
    · subst hrQ
      exact (sum_mergeAdj_pair_le hf a).trans (hf.safe _ _ (hfa rfl) hm hq).2
    · exact (sum_mergeAdj_other_le hf hMQ hrQ a).trans (G.degree_le hq)

/-- The mass of the conflicts between the rows `M` and `Q`. -/
noncomputable def linkMass (G : MeasuredGraph R V) (M Q : R) : ℝ :=
  ∑ m, G.mass M m * G.nbrMass M m Q

omit [DecidableEq R] in
theorem linkMass_symm (G : MeasuredGraph R V) (M Q : R) : G.linkMass M Q = G.linkMass Q M := by
  simp only [linkMass, nbrMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun m _ ↦ ?_
  by_cases h : G.adj M m Q q
  · rw [ite_eq_left h, ite_eq_left (G.symm h)]
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (G.symm h')]
    ring

/-- Merging `M` into `Q` removes the conflicts between them and creates no new ones. -/
theorem conflict_merge_le (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) :
    (G.merge M Q f hf hMQ).conflict + 2 * G.linkMass M Q ≤ G.conflict := by
  classical
  set T : R → ℝ := fun r ↦ ∑ v, G.mass r v * G.degree r v with hT
  have hrow : ∀ r, ∑ a, G.mergeMass M Q f r a * (G.merge M Q f hf hMQ).degree r a ≤
      T r - (if r = M then T M else 0) + (if r = Q then T M - 2 * G.linkMass M Q else 0) := by
    intro r
    by_cases hrM : r = M
    · subst hrM
      simp [hMQ, degree, nbrMass, merge, mergeAdj]
    rw [ite_eq_right hrM, sub_zero]
    by_cases hrQ : r = Q
    · subst hrQ
      rw [ite_eq_left rfl]
      calc _ ≤ ∑ a, (G.mergeMass M r f r a * (G.degree M a.1 - G.nbrMass M a.1 r) +
              G.mergeMass M r f r a * (G.degree r a.2 - G.nbrMass r a.2 M)) := by
            refine sum_le_sum fun a _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left
              ((sum_mergeAdj_pair_le hf a).trans (sum_union_le hMQ _ _)) (mergeMass_nonneg hf r a)
        _ = _ := by
            rw [sum_add_distrib, sum_mergeMass_fst hf fun m ↦ G.degree M m - G.nbrMass M m r,
              sum_mergeMass_snd hf r fun q ↦ G.degree r q - G.nbrMass r q M]
            have h := G.linkMass_symm M r
            simp only [linkMass] at h
            simp only [mul_sub, sum_sub_distrib, hT, linkMass]
            linarith
    · rw [ite_eq_right hrQ, add_zero, hT]
      dsimp only
      rw [← sum_mergeMass_snd hf r fun v ↦ G.degree r v]
      exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_mergeAdj_other_le hf hMQ hrQ a)
        (mergeMass_nonneg hf r a)
  have h := sum_le_sum fun r (_ : r ∈ univ) ↦ hrow r
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ M, sum_ite_eq' univ Q,
    ite_eq_left (mem_univ M), ite_eq_left (mem_univ Q)] at h
  change ∑ r, ∑ a, G.mergeMass M Q f r a * _ + _ ≤ ∑ r, T r
  linarith

/-- Two choices `x` and `c` for the original graph, put together to a choice for the merged graph.
The pair in row `Q` consists of the labels of `x` in `M` and `Q`; the labels of `c` fill the
coordinates that play no role. -/
def lift (M Q : R) (x c : R → V) (r : R) : V × V :=
  if r = Q then (x M, x Q) else if r = M then (c M, c Q) else (c r, x r)

theorem massProd_lift (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (x c : R → V) :
    (G.merge M Q f hf hMQ).massProd (lift M Q x c) =
      G.massProd x * (∏ r, G.mass M (c r)) * f (x M) (x Q) := by
  have split : ∀ g : R → ℝ, ∏ r, g r = g M * (g Q * ∏ r ∈ (univ.erase M).erase Q, g r) := by
    intro g
    rw [mul_prod_erase _ g (mem_erase.mpr ⟨hMQ.symm, mem_univ Q⟩), mul_prod_erase _ g (mem_univ M)]
  have rest : ∏ r ∈ (univ.erase M).erase Q, G.mergeMass M Q f r (lift M Q x c r) =
      (∏ r ∈ (univ.erase M).erase Q, G.mass M (c r)) *
        ∏ r ∈ (univ.erase M).erase Q, G.mass r (x r) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    simp only [mem_erase, mem_univ, and_true] at hr
    simp [mergeMass, lift, hr.1, hr.2]
  change ∏ r, G.mergeMass M Q f r (lift M Q x c r) = _
  rw [split, rest, massProd, split fun r ↦ G.mass r (x r), split fun r ↦ G.mass M (c r)]
  simp only [mergeMass, lift, ite_true, ite_eq_right hMQ]
  ring

omit [Fintype R] [Fintype V] in
/-- Every choice for the merged graph arises from exactly one pair of choices. -/
theorem lift_bijective (hMQ : M ≠ Q) :
    Function.Bijective fun p : (R → V) × (R → V) ↦ lift M Q p.1 p.2 := by
  let x : (R → V × V) → R → V := fun z r ↦ if r = M then (z Q).1 else (z r).2
  let c : (R → V × V) → R → V := fun z r ↦ if r = Q then (z M).2 else (z r).1
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ (x z, c z), fun p ↦ ?_, fun z ↦ ?_⟩
  · refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · by_cases hM : r = M
      · simp [x, lift, hM]
      · by_cases hQ : r = Q <;> simp [x, lift, hM, hQ, hMQ.symm]
    · by_cases hQ : r = Q
      · simp [c, lift, hQ, hMQ]
      · by_cases hM : r = M <;> simp [c, lift, hM, hQ, hMQ]
  · funext r
    by_cases hQ : r = Q
    · simp [x, lift, hQ, hMQ.symm]
    · by_cases hM : r = M <;> simp [x, c, lift, hM, hQ, hMQ]

/-- An average over the merged graph, as an average over two choices for the original one. -/
theorem sum_merge (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (H : (R → V × V) → ℝ) :
    ∑ z, (G.merge M Q f hf hMQ).massProd z * H z = ∑ x, G.massProd x *
      (f (x M) (x Q) * ∑ c : R → V, (∏ r, G.mass M (c r)) * H (lift M Q x c)) := by
  rw [← (lift_bijective hMQ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [massProd_lift, mul_sum]
  exact sum_congr rfl fun c _ ↦ by ring

/-- The density on the original graph that belongs to the density `ρ` on the merged graph. -/
def pullback (G : MeasuredGraph R V) (M Q : R) (f : V → V → ℝ) (ρ : (R → V × V) → ℝ)
    (x : R → V) : ℝ :=
  f (x M) (x Q) * ∑ c : R → V, (∏ r, G.mass M (c r)) * ρ (lift M Q x c)

theorem sum_pullback (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q) (ρ : (R → V × V) → ℝ)
    (H : (R → V) → ℝ) (K : (R → V × V) → ℝ) (hK : ∀ x c, K (lift M Q x c) = H x) :
    ∑ x, G.massProd x * G.pullback M Q f ρ x * H x =
      ∑ z, (G.merge M Q f hf hMQ).massProd z * ρ z * K z := by
  simp only [mul_assoc]
  rw [sum_merge hf hMQ fun z ↦ ρ z * K z]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [pullback, hK, ← mul_assoc, ← sum_mul]

theorem IsLaw.pullback {ρ : (R → V × V) → ℝ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
    (hρ : (G.merge M Q f hf hMQ).IsLaw ρ) : G.IsLaw (G.pullback M Q f ρ) where
  nonneg x := mul_nonneg (hf.nonneg _ _) (sum_nonneg fun c _ ↦
    mul_nonneg (prod_nonneg fun r _ ↦ G.mass_nonneg M (c r)) (hρ.nonneg _))
  sum_eq := by
    have h := sum_pullback hf hMQ ρ (fun _ ↦ 1) (fun _ ↦ 1) fun _ _ ↦ rfl
    simpa only [mul_one, hρ.sum_eq] using h
  marginal r h := by
    by_cases hr : r = M
    · subst hr
      rw [sum_pullback hf hMQ ρ (fun x ↦ h (x r)) (fun z ↦ h (z Q).1) fun x c ↦ by simp [lift],
        hρ.marginal Q fun a ↦ h a.1]
      exact sum_mergeMass_fst hf h
    · rw [sum_pullback hf hMQ ρ (fun x ↦ h (x r)) (fun z ↦ h (z r).2) fun x c ↦ by
          by_cases hQ : r = Q <;> simp [lift, hr, hQ],
        hρ.marginal r fun a ↦ h a.2]
      exact sum_mergeMass_snd hf r h
  indep x hx hne := by
    obtain ⟨hf0, hsum⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hc0, hρ0⟩ := mul_ne_zero_iff.mp hc
    have hpos : 0 < (G.merge M Q f hf hMQ).massProd (lift M Q x c) := by
      rw [massProd_lift]
      exact mul_pos (mul_pos hx ((prod_nonneg fun r _ ↦ G.mass_nonneg M (c r)).lt_of_ne' hc0))
        ((hf.nonneg _ _).lt_of_ne' hf0)
    have hind := hρ.indep _ hpos hρ0
    have hsnd : ∀ r, r ≠ M → (lift M Q x c r).2 = x r := by
      intro r hr
      by_cases hQ : r = Q <;> simp [lift, hr, hQ]
    have hfst : (lift M Q x c Q).1 = x M := by simp [lift]
    have hM : ∀ s, ¬ G.adj M (x M) s (x s) := by
      intro s h
      have hs : s ≠ M := (G.ne h).symm
      by_cases hQ : s = Q
      · subst hQ
        exact (hf.safe _ _ hf0 (G.mass_pos_of_massProd_pos hx M)
          (G.mass_pos_of_massProd_pos hx s)).1 h
      · exact hind Q s ⟨Ne.symm hQ, hMQ.symm, hs, .inr (.inl ⟨rfl, by rwa [hfst, hsnd s hs]⟩)⟩
    intro r s h
    by_cases hr : r = M
    · subst hr; exact hM s h
    by_cases hs : s = M
    · subst hs; exact hM r (G.symm h)
    exact hind r s ⟨G.ne h, hr, hs, .inl (by rwa [hsnd r hr, hsnd s hs])⟩

/-- The information of the pulled back law: that of the law on the pairs is added. -/
theorem information_pullback_le {ρ : (R → V × V) → ℝ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
    (hρ : (G.merge M Q f hf hMQ).IsLaw ρ) :
    G.information (G.pullback M Q f ρ) ≤ (G.merge M Q f hf hMQ).information ρ +
      ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) := by
  have hP : ∑ c : R → V, ∏ r, G.mass M (c r) = 1 := by
    have h := prod_univ_sum (fun _ : R ↦ (univ : Finset V)) fun _ ↦ G.mass M
    rw [Fintype.piFinset_univ] at h
    exact h.symm.trans (prod_eq_one fun r _ ↦ G.sum_mass M)
  have hP0 : ∀ c : R → V, 0 ≤ ∏ r, G.mass M (c r) := fun c ↦
    prod_nonneg fun r _ ↦ G.mass_nonneg M (c r)
  have hpair : ∑ x, G.massProd x * G.pullback M Q f ρ x * Real.log (f (x M) (x Q)) =
      ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) := by
    rw [sum_pullback hf hMQ ρ _ (fun z ↦ Real.log (f (z Q).1 (z Q).2)) fun x c ↦ by simp [lift],
      hρ.marginal Q fun a ↦ Real.log (f a.1 a.2), Fintype.sum_prod_type]
    simp [merge, mergeMass]
  have hrest : (G.merge M Q f hf hMQ).information ρ = _ :=
    sum_merge hf hMQ fun z ↦ ρ z * Real.log (ρ z)
  rw [hrest, ← hpair, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.massProd_nonneg x)
  set g := ∑ c : R → V, (∏ r, G.mass M (c r)) * ρ (lift M Q x c) with hg
  have hconv : g * Real.log g ≤
      ∑ c : R → V, (∏ r, G.mass M (c r)) * (ρ (lift M Q x c) * Real.log (ρ (lift M Q x c))) := by
    simpa only [smul_eq_mul] using Real.convexOn_mul_log.map_sum_le (t := univ)
      (w := fun c : R → V ↦ ∏ r, G.mass M (c r)) (p := fun c ↦ ρ (lift M Q x c))
      (fun c _ ↦ hP0 c) hP fun c _ ↦ hρ.nonneg _
  change f (x M) (x Q) * g * Real.log (f (x M) (x Q) * g) ≤ _ + f (x M) (x Q) * g * _
  have h := mul_le_mul_of_nonneg_left hconv (hf.nonneg (x M) (x Q))
  rcases eq_or_ne (f (x M) (x Q)) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne g 0 with h1 | h1
  · simpa [h1] using h
  rw [Real.log_mul h0 h1]
  linarith

/-- **Merging two rows.** A random independent transversal of the merged graph gives one of the
original graph. -/
theorem HasLaw.of_merge {n : ℕ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
    (hf4 : ∀ m q, f m q ≤ 4)
    (h1 : ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤ Real.log 2)
    (h2 : ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤
      2 * Real.log 2 - 1 + 4 * (1 - Real.log 2) * G.linkMass M Q)
    (h : (G.merge M Q f hf hMQ).HasLaw n) : G.HasLaw (n + 1) := by
  obtain ⟨ρ, hρ, h4, hi1, hi2⟩ := h
  have hinfo := information_pullback_le hf hMQ hρ
  refine ⟨_, hρ.pullback hf hMQ, fun x ↦ ?_, ?_, ?_⟩
  · have hle : ∑ c : R → V, (∏ r, G.mass M (c r)) * ρ (lift M Q x c) ≤ 4 ^ n := by
      calc _ ≤ ∑ c : R → V, (∏ r, G.mass M (c r)) * (4 : ℝ) ^ n :=
            sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (h4 _)
              (prod_nonneg fun r _ ↦ G.mass_nonneg M (c r))
        _ = 4 ^ n := by
            have h := prod_univ_sum (fun _ : R ↦ (univ : Finset V)) fun _ ↦ G.mass M
            rw [Fintype.piFinset_univ] at h
            rw [← sum_mul, ← h, prod_eq_one fun r _ ↦ G.sum_mass M, one_mul]
    rw [pow_succ']
    exact mul_le_mul (hf4 _ _) hle (sum_nonneg fun c _ ↦ mul_nonneg
      (prod_nonneg fun r _ ↦ G.mass_nonneg M (c r)) (hρ.nonneg _)) (by norm_num)
  · push_cast
    linarith
  · have hc := mul_le_mul_of_nonneg_left (conflict_merge_le hf hMQ)
      (show 0 ≤ 2 * (1 - Real.log 2) by linarith [log_two_le_one])
    push_cast
    linarith

/-- Two rows can be merged if every nonadjacent pair of their labels is safe. -/
theorem exists_coupling
    (h : ∀ m q, 0 < G.mass M m → 0 < G.mass Q q → ¬ G.adj M m Q q → G.Safe M Q m q) :
    ∃ f, G.IsCoupling M Q f ∧ (∀ m q, f m q ≤ 4) ∧
      ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤ Real.log 2 ∧
      ∑ m, ∑ q, G.mass M m * G.mass Q q * f m q * Real.log (f m q) ≤
        2 * Real.log 2 - 1 + 4 * (1 - Real.log 2) * G.linkMass M Q := by
  classical
  have half : ∀ r s v, 0 < G.mass r v →
      1 / 2 ≤ ∑ w, G.mass s w * (1 - if G.adj r v s w then 1 else 0) := by
    intro r s v hv
    have h1 : G.nbrMass r v s ≤ 1 / 2 :=
      (single_le_sum (fun s _ ↦ G.nbrMass_nonneg r v s) (mem_univ s)).trans
        (G.sum_nbr_le r v hv)
    simp only [mul_sub, mul_one, sum_sub_distrib, G.sum_mass]
    change 1 / 2 ≤ 1 - G.nbrMass r v s
    linarith
  obtain ⟨f, hf0, hfS, hrow, hcol, hf4, h2, h3⟩ := exists_density (G.mass M) (G.mass Q)
    (G.mass_nonneg M) (G.mass_nonneg Q) (G.sum_mass M) (G.sum_mass Q)
    (fun m q ↦ G.mass M m = 0 ∨ G.mass Q q = 0 ∨ ¬ G.adj M m Q q)
    (fun m ↦ by
      rcases (G.mass_nonneg M m).eq_or_lt with hm | hm
      · simp only [← hm, true_or, ite_true, G.sum_mass]; norm_num
      · refine (half M Q m hm).trans (sum_le_sum fun q _ ↦ ?_)
        have := G.mass_nonneg Q q
        by_cases hq : G.adj M m Q q <;> split_ifs <;> simp_all)
    (fun q ↦ by
      rcases (G.mass_nonneg Q q).eq_or_lt with hq | hq
      · simp only [← hq, true_or, or_true, ite_true, G.sum_mass]; norm_num
      · refine (half Q M q hq).trans (sum_le_sum fun m _ ↦ ?_)
        have := G.mass_nonneg M m
        have hs : G.adj Q q M m ↔ G.adj M m Q q := ⟨G.symm, G.symm⟩
        by_cases hm : G.adj M m Q q <;> split_ifs <;> simp_all)
  have hα : ∑ m, ∑ q, G.mass M m * G.mass Q q *
      (if G.mass M m = 0 ∨ G.mass Q q = 0 ∨ ¬ G.adj M m Q q then 0 else 1) = G.linkMass M Q := by
    simp only [linkMass, nbrMass, mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun q _ ↦ ?_
    by_cases hm : G.mass M m = 0
    · simp [hm]
    by_cases hq : G.mass Q q = 0
    · simp [hq]
    by_cases ha : G.adj M m Q q <;> simp [hm, hq, ha]
  rw [hα] at h3
  have hinfo := sum_mul_log_le (G.mass_nonneg M) (G.mass_nonneg Q) (G.sum_mass M) hf0 hrow le_rfl
  refine ⟨f, ⟨hf0, hrow, hcol, fun m q hne hm hq ↦ ?_⟩, hf4, hinfo.trans (by linarith),
    hinfo.trans (half_add_le h2 h3)⟩
  rcases hfS m q hne with h0 | h0 | h0
  exacts [absurd h0 hm.ne', absurd h0 hq.ne', h m q hm hq h0]

end MeasuredGraph

end DenseLinks
