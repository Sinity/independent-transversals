module

public import WeakLinks.Clean.Pick
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The requirements after a batch

After a batch the averages, the sums over neighbours and the numbers of dropped neighbours must be
near their means. Each of them is a sum of independent terms, because the sample has no short
cycles. So each requirement fails with a probability that is exponentially small in `m`.
-/

@[expose] public noncomputable section

open Finset Real ProductLaw
open scoped Classical

namespace ProductLaw

variable {I : Type*} [Fintype I] {α : I → Type*} [∀ c, Fintype (α c)] {w : ∀ c, α c → ℝ}
  {P Q : (∀ c, α c) → Prop}

/-- The indicator function of an event. -/
def ind (P : (∀ c, α c) → Prop) (x : ∀ c, α c) : ℝ := if P x then 1 else 0

omit [Fintype I] [∀ c, Fintype (α c)] in
theorem ind_congr {x y : ∀ c, α c} (h : P x ↔ P y) : ind P x = ind P y := if_congr h rfl rfl

omit [Fintype I] [∀ c, Fintype (α c)] in
theorem abs_ind_le (x : ∀ c, α c) : |ind P x| ≤ 1 := by
  unfold ind
  split_ifs <;> simp

theorem prob_or_le (hw : IsLaws w) : prob w (fun x ↦ P x ∨ Q x) ≤ prob w P + prob w Q := by
  unfold prob
  rw [← expect_add]
  refine expect_mono hw fun x ↦ ?_
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

/-- Events that depend on disjoint sets of coordinates are independent. -/
theorem prob_and (hw : IsLaws w) {Z Z' : Finset I} (hP : DependsOn' (ind P) Z)
    (hQ : DependsOn' (ind Q) Z') (h : Disjoint Z Z') :
    prob w (fun x ↦ P x ∧ Q x) = prob w P * prob w Q := by
  refine Eq.trans ?_ (expect_mul hw hP hQ h)
  refine congrArg (ProductLaw.expect w) (funext fun x ↦ ?_)
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

end ProductLaw

namespace WeakLinks.Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} (X : Sample B V m) {k K : ℕ} {U η : ℝ}
  {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- The blocks whose picks decide whether `p` is hit. -/
def hitters (col : B → ℕ) (j : ℕ) (p : V) : Finset B :=
  (X.nbrs col j p).image fun z ↦ (X.home z).1

omit [Fintype B] in
theorem hit_congr {x y : B → Fin m} {p : V} (h : ∀ β ∈ X.hitters col j p, x β = y β) :
    X.Hit col j x p ↔ X.Hit col j y p :=
  exists_congr fun _ ↦ and_congr_right fun hz ↦ by rw [h _ (mem_image_of_mem _ hz)]

theorem nextFactor_congr {x y : B → Fin m} {p : V} (h : ∀ β ∈ X.hitters col j p, x β = y β) :
    X.nextFactor col j M x p = X.nextFactor col j M y p :=
  if_congr (X.hit_congr h) rfl rfl

theorem dependsOn_prod_nextFactor (T : Finset V) :
    DependsOn' (fun x ↦ ∏ p ∈ T, X.nextFactor col j M x p) (T.biUnion (X.hitters col j)) :=
  fun _ _ h ↦ prod_congr rfl fun p hp ↦ X.nextFactor_congr fun β hβ ↦
    h β (mem_biUnion.mpr ⟨p, hp, hβ⟩)

theorem hitters_subset_zone {y z : V} (hne : y ≠ z) (h : (X.home y).1 = (X.home z).1) :
    X.hitters col j y ⊆ X.zone z := by
  intro β hβ
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hβ
  exact mem_filter.mpr ⟨mem_univ _, .inr ⟨y, p, hne, h, (mem_filter.mp hp).2.1, rfl⟩⟩

/-- The bound for all terms. -/
def termBound (k : ℕ) (U : ℝ) : ℝ := 3 ^ k * (1 + U + k)

/-- The rate of the exponential bound. -/
def rate (k K : ℕ) (U η : ℝ) : ℝ := η ^ 2 / (8 * K ^ 4 * termBound k U ^ 2)

/-- The choice of `z` is picked, or the pick of its block has another point that is hit. If the
block of `z` is dropped, this happens. The events for different neighbours of a point are
independent. -/
def Struck (col : B → ℕ) (j : ℕ) (z : V) (x : B → Fin m) : Prop :=
  x (X.home z).1 = (X.home z).2 ∨
    ∃ q ∈ (X.points ((X.home z).1, x (X.home z).1)).erase z, X.Hit col j x q

theorem dependsOn_struck (z : V) : DependsOn' (ind (X.Struck col j z)) (X.zone z) := by
  intro x y hxy
  have h1 : x (X.home z).1 = y (X.home z).1 := hxy _ (mem_filter.mpr ⟨mem_univ _, .inl rfl⟩)
  refine ind_congr ?_
  unfold Struck
  rw [h1]
  refine or_congr Iff.rfl (exists_congr fun q ↦ and_congr_right fun hq ↦
    X.hit_congr fun β hβ ↦ hxy β ?_)
  exact X.hitters_subset_zone (ne_of_mem_erase hq)
    (by rw [(mem_filter.mp (mem_of_mem_erase hq)).2]) hβ

omit [Fintype B] in
theorem Dropped.struck {x : B → Fin m} {z : V} (h : X.Dropped col j x (X.home z).1) :
    X.Struck col j z x := by
  obtain ⟨q, hq, hx⟩ := h
  by_cases hqz : q = z
  · subst hqz
    exact .inl (congrArg Prod.snd (mem_filter.mp hq).2).symm
  · exact .inr ⟨q, mem_erase.mpr ⟨hqz, hq⟩, hx⟩

variable {X}

theorem Clean.disjoint_hitters (hX : X.Clean k U η) {p q : V}
    (h : (X.home p).1 = (X.home q).1) (hne : p ≠ q) :
    Disjoint (X.hitters col j p) (X.hitters col j q) := by
  refine disjoint_left.mpr fun β hp hq ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨z', hz', h'⟩ := mem_image.mp hq
  exact hne (hX.single p z q z' (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1 h h'.symm).1

theorem Clean.U_nonneg (hX : X.Clean k U η) (c : B × Fin m) : 0 ≤ U :=
  (abs_nonneg _).trans (hX.abs_u_le c)

theorem Clean.load_nonneg (hX : X.Clean k U η) (c : B × Fin m) : 0 ≤ X.load c :=
  sum_nonneg fun p _ ↦ hX.θ_nonneg p

theorem Clean.load_le (hX : X.Clean k U η) (c : B × Fin m) : X.load c ≤ k := by
  refine (sum_le_card_nsmul _ _ 1 fun p _ ↦ hX.θ_le_one p).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (hX.card_points_le c)

theorem Clean.abs_test_le (hX : X.Clean k U η) (i : Fin 3) (c : B × Fin m) :
    |X.test i c| ≤ 1 + U + k := by
  have h1 := hX.U_nonneg c
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  fin_cases i
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith
  · change |X.u c| ≤ _
    linarith [hX.abs_u_le c]
  · change |X.load c| ≤ _
    rw [abs_of_nonneg (hX.load_nonneg c)]
    linarith [hX.load_le c]

/-- Hoeffding's inequality in the form in which it is used here. -/
theorem prob_tail_le {w : B → Fin m → ℝ} (hw : IsLaws w) {κ : Type*} (s : Finset κ)
    (Z : κ → Finset B) (disjoint : (s : Set κ).PairwiseDisjoint Z) (f : κ → (B → Fin m) → ℝ)
    (dep : ∀ e ∈ s, DependsOn' (f e) (Z e)) (hU : 0 ≤ U) (hη : 0 ≤ η) (hK : 0 < K) (hm : 0 < m)
    (bound : ∀ e ∈ s, ∀ x, |f e x| ≤ termBound k U) (hs : #s ≤ m) {t : ℝ}
    (ht : η * m / K ^ 2 ≤ t) :
    prob w (fun x ↦ t ≤ ∑ e ∈ s, (f e x - expect w (f e))) ≤ exp (-(rate k K U η * m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hb : 0 < termBound k U := by unfold termBound; positivity
  have h0 : 0 ≤ η * m / K ^ 2 := by positivity
  refine (prob_sum_ge_le hw s Z disjoint f dep hb (h0.trans ht) bound m hs hm).trans
    (exp_le_exp.mpr (neg_le_neg ?_))
  calc rate k K U η * m = (η * m / K ^ 2) ^ 2 / (8 * m * termBound k U ^ 2) := by
        unfold rate
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ht 2) (by positivity)

namespace Inv

variable (h : X.Inv col j O M k K η) (hX : X.Clean k U η) (hcol : X.Balanced col K η)
  (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m)
include h hX hcol hη hη' hj hm

theorem nextFactor_le_three (x : B → Fin m) (p : V) : X.nextFactor col j M x p ≤ 3 := by
  have hl := one_third_le_level hη hη' (Nat.succ_le_of_lt hj)
  refine (h.nextFactor_le hX hcol hη hη' hj hm x p).trans ?_
  have h1 : level η K (j + 1) ^ (-((X.θ p + 6 * η) / (1 + 6 * η))) ≤
      level η K (j + 1) ^ (-1 : ℝ) :=
    rpow_le_rpow_of_exponent_ge (by linarith) (level_le_one hη)
      (neg_le_neg (div_le_one_of_le₀ (by linarith [hX.θ_le_one p]) (by positivity)))
  refine h1.trans ?_
  rw [rpow_neg_one]
  exact (inv_anti₀ (by norm_num) hl).trans (by norm_num)

theorem abs_prod_nextFactor_le (x : B → Fin m) {T : Finset V} (hT : #T ≤ k) :
    |∏ p ∈ T, X.nextFactor col j M x p| ≤ 3 ^ k := by
  have h0 := h.nextFactor_nonneg hX hcol hη hη' hj hm x
  rw [abs_of_nonneg (prod_nonneg fun p _ ↦ h0 p)]
  refine (prod_le_prod₀ (fun p _ ↦ h0 p) fun p _ ↦
    h.nextFactor_le_three hX hcol hη hη' hj hm x p).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) hT

/-- The factors are unchanged on average, also in products over points of one block. -/
theorem expect_prod_nextFactor {T : Finset V} {β : B} (hT : ∀ p ∈ T, (X.home p).1 = β) :
    expect (X.pick col j M) (fun x ↦ ∏ p ∈ T, X.nextFactor col j M x p) = ∏ p ∈ T, M p := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  rw [expect_prod hpick T (X.hitters col j)
    (fun p hp q hq hne ↦ hX.disjoint_hitters ((hT p hp).trans (hT q hq).symm) hne)
    (fun p x ↦ X.nextFactor col j M x p) fun p _ x y ↦ X.nextFactor_congr]
  refine prod_congr rfl fun p _ ↦ ?_
  have h1 := h.one_sub_prob_hit_pos hX hcol hη hη' hj hm p
  set a := prob (X.pick col j M) fun x ↦ X.Hit col j x p with ha
  have h2 : ∀ x, X.nextFactor col j M x p =
      M p / (1 - a) * (1 + -1 * if X.Hit col j x p then 1 else 0) := fun x ↦ by
    unfold nextFactor
    split_ifs <;> simp [ha]
  simp only [h2]
  rw [expect_const_mul, expect_add, expect_const hpick, expect_const_mul]
  change M p / (1 - a) * (1 + -1 * a) = M p
  rw [neg_one_mul, ← sub_eq_add_neg, div_mul_cancel₀ _ h1.ne']

/-- The averages after the batch. -/
theorem prob_mean_le (β : B) (i : Fin 3) :
    prob (X.pick col j M) (fun x ↦ η / K <
      |Sample.mean (fun c ↦ X.mass (X.nextFactor col j M x) c * X.test i c) β -
        Sample.mean (fun c ↦ X.mass M c * X.test i c) β|) ≤ 2 * exp (-(rate k K U η * m)) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK : 0 < K := j.zero_le.trans_lt hj
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hU := hX.U_nonneg (β, ⟨0, hm⟩)
  let f : ℝ → Fin m → (B → Fin m) → ℝ := fun s t x ↦
    s * X.test i (β, t) * X.mass (X.nextFactor col j M x) (β, t)
  have hf : ∀ s t, expect (X.pick col j M) (f s t) = s * X.test i (β, t) * X.mass M (β, t) :=
    fun s t ↦ by
      unfold f mass
      rw [expect_const_mul, h.expect_prod_nextFactor hX hcol hη hη' hj hm (T := X.points (β, t))
        (β := β) fun p hp ↦ congrArg Prod.fst (mem_filter.mp hp).2]
  have tail : ∀ s : ℝ, |s| = 1 → prob (X.pick col j M) (fun x ↦ η * m / K ≤
      ∑ t, (f s t x - expect (X.pick col j M) (f s t))) ≤ exp (-(rate k K U η * m)) := by
    intro s hs
    refine prob_tail_le hpick univ
      (fun t ↦ (X.points (β, t)).biUnion (X.hitters col j)) (fun t _ t' _ hne ↦ ?_) (f s)
      (fun t _ x y hxy ↦ ?_) hU hη hK hm (fun t _ x ↦ ?_) (by simp) ?_
    · refine (disjoint_biUnion_left _ _ _).mpr fun p hp ↦
        (disjoint_biUnion_right _ _ _).mpr fun q hq ↦ ?_
      have hp := (mem_filter.mp hp).2
      have hq := (mem_filter.mp hq).2
      refine hX.disjoint_hitters (by rw [hp, hq]) ?_
      rintro rfl
      exact hne (congrArg Prod.snd (hp.symm.trans hq))
    · exact congrArg (s * X.test i (β, t) * ·) (X.dependsOn_prod_nextFactor _ x y hxy)
    · unfold f mass termBound
      rw [abs_mul, abs_mul, hs, one_mul, mul_comm]
      exact mul_le_mul (h.abs_prod_nextFactor_le hX hcol hη hη' hj hm x (hX.card_points_le _))
        (hX.abs_test_le i _) (abs_nonneg _) (by positivity)
    · refine div_le_div_of_nonneg_left (by positivity) hK' ?_
      exact le_self_pow₀ (Nat.one_le_cast.mpr hK) two_ne_zero
  have hsum : ∀ s x, ∑ t, (f s t x - expect (X.pick col j M) (f s t)) =
      s * m * (Sample.mean (fun c ↦ X.mass (X.nextFactor col j M x) c * X.test i c) β -
        Sample.mean (fun c ↦ X.mass M c * X.test i c) β) := by
    intro s x
    simp only [hf, f]
    rw [Sample.mean, Sample.mean, ← sub_div, mul_assoc, mul_div_cancel₀ _ hm'.ne',
      ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun t _ ↦ by ring
  rw [two_mul]
  refine (prob_mono hpick (Q := fun x ↦ ∃ s ∈ ({1, -1} : Finset ℝ), η * m / K ≤
    ∑ t, (f s t x - expect (X.pick col j M) (f s t))) fun x hx ↦ ?_).trans
    ((prob_exists_le hpick _ _).trans ?_)
  · rcases lt_abs.mp hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [hsum, one_mul, mul_comm η, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.le hm'.le
    · refine ⟨-1, by simp, ?_⟩
      rw [hsum, neg_one_mul, neg_mul, ← mul_neg, mul_comm η, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.le hm'.le
  · rw [sum_pair (by norm_num)]
    exact add_le_add (tail 1 abs_one) (tail (-1) (by simp))

omit h hη in
theorem card_nbrs_le (p : V) (l : ℕ) : (#(X.nbrs col l p) : ℝ) ≤ m / K := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  refine (hcol p l).trans ?_
  rw [div_le_div_iff₀ (by positivity) hK']
  have h1 : (X.θ p + 2 * η) * (m * K) ≤ 2 * (m * K) :=
    mul_le_mul_of_nonneg_right (by linarith [hX.θ_le_one p]) (by positivity)
  linarith

omit h hη in
theorem card_nbrs_le_nat (p : V) (l : ℕ) : #(X.nbrs col l p) ≤ m := by
  have h1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (j.zero_le.trans_lt hj)
  exact_mod_cast (card_nbrs_le hX hcol hη' hj hm p l).trans
    (div_le_self (Nat.cast_nonneg m) h1)

/-- The sums over the neighbours of a later colour. -/
theorem prob_link_le (p : V) (l : ℕ) :
    prob (X.pick col j M) (fun x ↦
      ∑ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, M q + η * m / K ^ 2 <
        ∑ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, X.nextFactor col j M x q) ≤
      exp (-(rate k K U η * m)) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hU := hX.U_nonneg (X.home p)
  let f : V → (B → Fin m) → ℝ := fun z x ↦
    ∏ q ∈ (X.points (X.home z)).erase z, X.nextFactor col j M x q
  have home : ∀ z, ∀ q ∈ (X.points (X.home z)).erase z, (X.home q).1 = (X.home z).1 :=
    fun z q hq ↦ congrArg Prod.fst (mem_filter.mp (mem_of_mem_erase hq)).2
  have hf : ∀ z, expect (X.pick col j M) (f z) =
      ∏ q ∈ (X.points (X.home z)).erase z, M q := fun z ↦
    h.expect_prod_nextFactor hX hcol hη hη' hj hm (home z)
  refine (prob_mono hpick fun x hx ↦ ?_).trans (prob_tail_le (k := k) hpick (X.nbrs col l p) X.zone
    (fun z hz z' hz' ↦ hX.disjoint_zone p z z' (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1) f
    (fun z _ x y hxy ↦ X.dependsOn_prod_nextFactor _ x y fun β hβ ↦ ?_) hU hη
    (j.zero_le.trans_lt hj) hm (fun z _ x ↦ ?_)
    (card_nbrs_le_nat hX hcol hη' hj hm p l) le_rfl)
  · simp only [hf, sum_sub_distrib]
    exact (lt_sub_iff_add_lt'.mpr hx).le
  · obtain ⟨q, hq, hβ⟩ := mem_biUnion.mp hβ
    exact hxy β (X.hitters_subset_zone (ne_of_mem_erase hq) (home z q hq) hβ)
  · refine (h.abs_prod_nextFactor_le hX hcol hη hη' hj hm x
      ((card_erase_le).trans (hX.card_points_le _))).trans ?_
    unfold termBound
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])

omit h hcol hm in
theorem hit_bound_le (p : V) :
    (X.θ p + 6 * η) / (2 * K * level η K j) ≤ 2 / K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  have hl := one_third_le_level hη hη' hj.le
  rw [div_le_div_iff₀ (by positivity) hK']
  have h1 := mul_le_mul_of_nonneg_right
    (show X.θ p + 6 * η ≤ 4 * level η K j by linarith [hX.θ_le_one p]) hK'.le
  linarith

/-- The probability that the pick of a block contains a point that is hit. -/
theorem prob_exists_hit_le (β : B) :
    prob (X.pick col j M) (fun x ↦ ∃ q ∈ X.points (β, x β), X.Hit col j x q) ≤ 2 * k / K := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  have one : ∀ t, ∀ q ∈ X.points (β, t),
      prob (X.pick col j M) (fun x ↦ x β = t ∧ X.Hit col j x q) ≤
        X.pick col j M β t * (2 / K) := by
    intro t q hq
    have hq := (mem_filter.mp hq).2
    rw [prob_and hpick (Z := {β}) (Z' := X.hitters col j q)
      (fun x y hxy ↦ ind_congr (by rw [hxy β (mem_singleton_self β)]))
      (fun x y hxy ↦ ind_congr (X.hit_congr hxy)) (disjoint_singleton_left.mpr fun hβ ↦ ?_)]
    · exact mul_le_mul (prob_apply_eq hpick (β, t)).le
        ((h.prob_hit hX hcol hη hη' hj hm q).trans (hit_bound_le hX hη hη' hj q))
        (prob_nonneg hpick _) (hpick.nonneg β t)
    · obtain ⟨z, hz, hβ⟩ := mem_image.mp hβ
      exact hX.apart q z (mem_filter.mp hz).2.1 (by rw [hq, hβ])
  refine (prob_mono hpick (Q := fun x ↦ ∃ t ∈ univ, ∃ q ∈ X.points (β, t),
    x β = t ∧ X.Hit col j x q) fun x ⟨q, hq, hx⟩ ↦ ⟨x β, mem_univ _, q, hq, rfl, hx⟩).trans ?_
  refine (prob_exists_le hpick _ _).trans ((sum_le_sum fun t _ ↦ (prob_exists_le hpick _ _).trans
    ((sum_le_sum (one t)).trans (?_ : _ ≤ X.pick col j M β t * (2 * k / K)))).trans ?_)
  · rw [sum_const, nsmul_eq_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hpick.nonneg β t)
    rw [mul_comm (2 : ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hX.card_points_le _)) (by positivity)
  · rw [← sum_mul, hpick.sum_eq, one_mul]

theorem sum_prob_struck_le (p : V) :
    ∑ z ∈ X.nbrs col j p, prob (X.pick col j M) (X.Struck col j z) ≤
      2 / K + m / K * (2 * k / K) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  have h1 : ∀ z ∈ X.nbrs col j p, prob (X.pick col j M) (X.Struck col j z) ≤
      X.density M (X.home z) / m + 2 * k / K := by
    intro z hz
    refine (prob_or_le hpick).trans (add_le_add ?_ ?_)
    · rw [prob_apply_eq hpick, pick, ite_eq_left (mem_filter.mp hz).2.2]
    · refine (prob_mono hpick fun x hx ↦ ?_).trans
        (h.prob_exists_hit_le hX hcol hη hη' hj hm (X.home z).1)
      obtain ⟨q, hq, hx⟩ := hx
      exact ⟨q, mem_of_mem_erase hq, hx⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add ((h.prob_hit_le hX hcol hη hη' hj hm p).trans
      (hit_bound_le hX hη hη' hj p))
    (mul_le_mul_of_nonneg_right (card_nbrs_le hX hcol hη' hj hm p j) (by positivity))

/-- The number of neighbours of colour `j` in dropped blocks. -/
theorem prob_dropped_le (hmK : 2 * K ≤ m) (p : V) :
    prob (X.pick col j M) (fun x ↦ (2 * k + 2) * m / K ^ 2 <
      (#{z ∈ X.nbrs col j p | (X.home z).1 ∈ X.nextOpen col j O x} : ℝ)) ≤
      exp (-(rate k K U η * m)) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK : 0 < K := j.zero_le.trans_lt hj
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hU := hX.U_nonneg (X.home p)
  have h1 : (1 : ℝ) ≤ termBound k U :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have tail := prob_tail_le (k := k) (t := m / K ^ 2) hpick (X.nbrs col j p) X.zone
    (fun z hz z' hz' ↦ hX.disjoint_zone p z z' (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1)
    (fun z ↦ ind (X.Struck col j z)) (fun z _ ↦ X.dependsOn_struck z) hU hη hK hm
    (fun z _ x ↦ (abs_ind_le x).trans h1) (card_nbrs_le_nat hX hcol hη' hj hm p j)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hm'.le (by linarith)) (by positivity))
  refine (prob_mono hpick fun x hx ↦ ?_).trans tail
  rw [sum_sub_distrib]
  have h2 : (#{z ∈ X.nbrs col j p | (X.home z).1 ∈ X.nextOpen col j O x} : ℝ) ≤
      ∑ z ∈ X.nbrs col j p, ind (X.Struck col j z) x := by
    unfold ind
    rw [sum_boole]
    refine Nat.cast_le.mpr (card_le_card fun z hz ↦ ?_)
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, Dropped.struck X ((mem_filter.mp hd).2 (mem_filter.mp hz).2.2)⟩
  have h3 : (2 : ℝ) / K ≤ m / K ^ 2 := by
    rw [div_le_div_iff₀ hK' (by positivity)]
    have : (2 * K : ℝ) ≤ m := by exact_mod_cast hmK
    nlinarith
  have h4 : (2 * k + 2) * m / K ^ 2 = m / K * (2 * k / K) + 2 * (m / (K : ℝ) ^ 2) := by
    field_simp
  have h5 : ∑ z ∈ X.nbrs col j p, ProductLaw.expect (X.pick col j M) (ind (X.Struck col j z)) ≤
      2 / K + m / K * (2 * k / K) := h.sum_prob_struck_le hX hcol hη hη' hj hm p
  linarith

end Inv

end WeakLinks.Sample
