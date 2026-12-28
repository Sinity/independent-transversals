import Conc

/-!
# Test sums and the choice of a block

`A` is the set of filled rows, with the labels of the word `w`. `c r x ≥ 0` is the weight of the label
`x` of the row `r`, zero if the label is dead. `Tested` is condition (26) of the paper for one function
`μ` and one block `Bl`. `fill` is Lemma 7.6, `fill_pin` the form in which it is used. `ob_main` is the
inequality for one block in one round, for a block that is not rejected.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function
open scoped Classical
noncomputable section
namespace Sys
variable {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L)

/-- the labels of `z` on `C` are the filled ones, or alive -/
def Usable (A : Finset R) (w : R → L) (c : R → L → ℝ) (C : Finset R) (z : R → L) : Prop :=
  ∀ r ∈ C, (r ∈ A → z r = w r) ∧ (r ∉ A → c r (z r) ≠ 0)

/-- condition (7) -/
def Tested (A : Finset R) (w : R → L) (c : R → L → ℝ) (Bl : Finset R) (μ : (R → L) → ℝ)
    (e : ℝ) : Prop :=
  ∀ r ∈ Bl, r ∉ A → ∀ C ⊆ Bl, r ∉ C → ∀ z, Usable A w c C z →
    |∑ x, S.α r x * c r x * S.M (insert r C) μ (update z r x) - S.M C μ z| ≤ e

variable {S} {A : Finset R} {w : R → L} {c : R → L → ℝ} {Bl : Finset R}

lemma Usable.mono {C C' : Finset R} {z : R → L} (h : Usable A w c C z) (hC : C' ⊆ C) :
    Usable A w c C' z := fun r hr => h r (hC hr)

lemma M_const (T : Finset R) (a : ℝ) (y : R → L) : S.M T (fun _ => a) y = a := S.E_const a

lemma Tested.e0 {μ : (R → L) → ℝ} {e : ℝ} (h : S.Tested A w c Bl μ e) {r : R} (hr : r ∈ Bl)
    (hrA : r ∉ A) : 0 ≤ e :=
  (abs_nonneg _).trans (h r hr hrA ∅ (empty_subset _) (notMem_empty r) w
    fun _ h => absurd h (notMem_empty _))

lemma Tested.row {e : ℝ} (h : S.Tested A w c Bl (fun _ => 1) e) {r : R} (hr : r ∈ Bl)
    (hrA : r ∉ A) : |∑ x, S.α r x * c r x - 1| ≤ e := by
  have := h r hr hrA ∅ (empty_subset _) (notMem_empty r) w fun _ h => absurd h (notMem_empty _)
  simpa only [M_const, mul_one] using this

/-- total weight of the choices in the rows `I` -/
lemma fill_one (c0 : ∀ r x, 0 ≤ c r x) {e : ℝ} (e0 : 0 ≤ e)
    (h : S.Tested A w c Bl (fun _ => 1) e) (I : Finset R) (hI : I ⊆ Bl) (hA : Disjoint I A) :
    S.E (fun y => ∏ r ∈ I, c r (y r)) ≤ (1 + e) ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [S.E_const]
  | @insert r I hr ih =>
    rw [insert_subset_iff] at hI
    rw [disjoint_insert_left] at hA
    have d : Dep I fun y : R → L => ∏ r ∈ I, c r (y r) := fun y y' hy =>
      prod_congr rfl fun i hi => by rw [hy i hi]
    have e1 : ∀ y, S.Av r (fun y => ∏ r ∈ insert r I, c r (y r)) y
        = (∏ r ∈ I, c r (y r)) * ∑ x, S.α r x * c r x := fun y => by
      have h1 := S.Av_mul hr d (fun y => c r (y r)) y
      calc _ = S.Av r (fun y => (∏ r ∈ I, c r (y r)) * c r (y r)) y := by
            unfold Av
            refine sum_congr rfl fun x _ => ?_
            beta_reduce
            rw [prod_insert hr, mul_comm (c r _)]
        _ = _ := h1
        _ = _ := by simp only [Av, update_self]
    rw [← S.E_Av r, congrArg S.E (funext e1), S.E_mul_const, card_insert_of_notMem hr, pow_succ]
    have h2 := (abs_le.1 (h.row hI.1 hA.1)).2
    exact mul_le_mul (ih hI.2 hA.2) (by linarith)
      (sum_nonneg fun x _ => mul_nonneg (S.α0 r x) (c0 r x)) (by positivity)

/-- **Lemma 7.6 of the paper.** -/
theorem fill (c0 : ∀ r x, 0 ≤ c r x) {e : ℝ} (e0 : 0 ≤ e) {μ : (R → L) → ℝ}
    (h1 : S.Tested A w c Bl (fun _ => 1) e) (h : S.Tested A w c Bl μ e) {C : Finset R}
    (hC : C ⊆ Bl) {z : R → L} (hz : Usable A w c C z) (I : Finset R) (hI : I ⊆ Bl)
    (hA : Disjoint I A) (hIC : Disjoint I C) :
    |S.E (fun y => (∏ r ∈ I, c r (y r)) * S.M (C ∪ I) μ (C.piecewise z y)) - S.M C μ z|
      ≤ (1 + e) ^ I.card - 1 := by
  induction I using Finset.induction_on with
  | empty =>
    have : ∀ y, S.M C μ (C.piecewise z y) = S.M C μ z := fun y =>
      S.M_congr C μ fun i hi => piecewise_eq_of_mem _ _ _ hi
    simp [this, S.E_const]
  | @insert r I hr ih =>
    rw [insert_subset_iff] at hI
    rw [disjoint_insert_left] at hA hIC
    have ih' := ih hI.2 hA.2 hIC.2
    have d : Dep I fun y : R → L => ∏ r ∈ I, c r (y r) := fun y y' hy =>
      prod_congr rfl fun i hi => by rw [hy i hi]
    let G : (R → L) → ℝ := fun y =>
      ∑ x, S.α r x * c r x * S.M (insert r (C ∪ I)) μ (update (C.piecewise z y) r x)
    have e1 : ∀ y, S.Av r (fun y => (∏ r ∈ insert r I, c r (y r))
        * S.M (C ∪ insert r I) μ (C.piecewise z y)) y = (∏ r ∈ I, c r (y r)) * G y := fun y => by
      have h1 := S.Av_mul hr d
        (fun y => c r (y r) * S.M (C ∪ insert r I) μ (C.piecewise z y)) y
      calc _ = S.Av r (fun y => (∏ r ∈ I, c r (y r))
              * (c r (y r) * S.M (C ∪ insert r I) μ (C.piecewise z y))) y := by
            unfold Av
            refine sum_congr rfl fun x _ => ?_
            beta_reduce
            rw [prod_insert hr]; ring
        _ = _ := h1
        _ = _ := by
            congr 1
            unfold Av
            refine sum_congr rfl fun x _ => ?_
            beta_reduce
            rw [update_self, union_insert, ← update_piecewise_of_notMem _ _ _ hIC.1, mul_assoc]
    rw [← S.E_Av r, congrArg S.E (funext e1)]
    -- the row `r`
    have h2 : |S.E (fun y => (∏ r ∈ I, c r (y r)) * G y)
        - S.E (fun y => (∏ r ∈ I, c r (y r)) * S.M (C ∪ I) μ (C.piecewise z y))|
        ≤ (1 + e) ^ I.card * e := by
      rw [← S.E_sub]
      refine (S.abs_E_le _).trans ?_
      have h3 : ∀ y, |(∏ r ∈ I, c r (y r)) * G y
          - (∏ r ∈ I, c r (y r)) * S.M (C ∪ I) μ (C.piecewise z y)|
          ≤ (∏ r ∈ I, c r (y r)) * e := fun y => by
        have p0 : 0 ≤ ∏ r ∈ I, c r (y r) := prod_nonneg fun r _ => c0 r _
        rw [← mul_sub, abs_mul, abs_of_nonneg p0]
        by_cases hp : ∏ r ∈ I, c r (y r) = 0
        · rw [hp, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ p0
          refine h r hI.1 hA.1 (C ∪ I) (union_subset hC hI.2) (by simp [hIC.1, hr]) _ ?_
          intro j hj
          by_cases hjC : j ∈ C
          · rw [piecewise_eq_of_mem _ _ _ hjC]; exact hz j hjC
          · rw [piecewise_eq_of_notMem _ _ _ hjC]
            have hjI := (mem_union.1 hj).resolve_left hjC
            exact ⟨fun hjA => absurd hjA (disjoint_left.1 hA.2 hjI),
              fun _ => prod_ne_zero_iff.1 hp j hjI⟩
      refine (S.E_mono h3).trans ?_
      rw [S.E_mul_const]
      exact mul_le_mul_of_nonneg_right (fill_one c0 e0 h1 I hI.2 hA.2) e0
    rw [card_insert_of_notMem hr, pow_succ]
    have h4 := abs_sub_le (S.E fun y => (∏ r ∈ I, c r (y r)) * G y)
      (S.E fun y => (∏ r ∈ I, c r (y r)) * S.M (C ∪ I) μ (C.piecewise z y)) (S.M C μ z)
    linarith

/-- The labels of the rows in `T` are prescribed by `z`. The rows in `I` are chosen, `A ∩ Bl` is
filled, the other rows in `T` are only conditions in `μ`. -/
theorem fill_pin (c0 : ∀ r x, 0 ≤ c r x) {e : ℝ} (e0 : 0 ≤ e) {μ : (R → L) → ℝ}
    (h1 : S.Tested A w c Bl (fun _ => 1) e) (h : S.Tested A w c Bl μ e) {I T : Finset R}
    (hI : I ⊆ Bl) (hA : Disjoint I A) (hT : T ⊆ Bl) {z : R → L} (hz : Usable A w c T z) :
    |S.E (fun y => ind (∀ r ∈ T ∩ I, y r = z r) * ((∏ r ∈ I, c r (y r))
        * S.M (A ∩ Bl ∪ I ∪ T) μ ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)))
      - (∏ r ∈ T ∩ I, S.α r (z r) * c r (z r)) * S.M (A ∩ Bl ∪ T) μ ((A ∩ Bl).piecewise w z)|
      ≤ (∏ r ∈ T ∩ I, S.α r (z r) * c r (z r)) * ((1 + e) ^ I.card - 1) := by
  let F : (R → L) → ℝ := fun y => (∏ r ∈ I, c r (y r))
    * S.M (A ∩ Bl ∪ I ∪ T) μ ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
  have hC : A ∩ Bl ∪ T ⊆ Bl := union_subset inter_subset_right hT
  have hzC : Usable A w c (A ∩ Bl ∪ T) ((A ∩ Bl).piecewise w z) := fun r hr => by
    by_cases h2 : r ∈ A ∩ Bl
    · rw [piecewise_eq_of_mem _ _ _ h2]
      exact ⟨fun _ => rfl, fun h3 => absurd (mem_inter.1 h2).1 h3⟩
    · rw [piecewise_eq_of_notMem _ _ _ h2]
      exact hz r ((mem_union.1 hr).resolve_left h2)
  have hd : Disjoint (I \ T) (A ∩ Bl ∪ T) := by
    rw [disjoint_union_right]
    exact ⟨(hA.mono_left sdiff_subset).mono_right inter_subset_left, sdiff_disjoint⟩
  have h3 := fill c0 e0 h1 h hC hzC (I \ T) (sdiff_subset.trans hI) (hA.mono_left sdiff_subset) hd
  have e1 : S.E (fun y => ind (∀ r ∈ T ∩ I, y r = z r) * F y)
      = (∏ r ∈ T ∩ I, S.α r (z r)) * S.M (T ∩ I) F z := by
    rw [← S.E_pin]
    congr 1; funext y
    by_cases hy : ∀ r ∈ T ∩ I, y r = z r
    · rw [ind_true hy, ite_eq_left hy, one_mul]
    · rw [ind_false hy, ite_eq_right hy, zero_mul]
  have e2 : S.M (T ∩ I) F z = (∏ r ∈ T ∩ I, c r (z r))
      * S.E (fun y => (∏ r ∈ I \ T, c r (y r))
        * S.M (A ∩ Bl ∪ T ∪ I \ T) μ ((A ∩ Bl ∪ T).piecewise ((A ∩ Bl).piecewise w z) y)) := by
    rw [← S.E_smul]
    unfold M; congr 1; funext y
    change (∏ r ∈ I, c r ((T ∩ I).piecewise z y r)) * _ = _
    have p : ∏ r ∈ I, c r ((T ∩ I).piecewise z y r)
        = (∏ r ∈ T ∩ I, c r (z r)) * ∏ r ∈ I \ T, c r (y r) := by
      rw [← prod_inter_mul_prod_sdiff I T, inter_comm]
      congr 1
      · exact prod_congr rfl fun r hr => by rw [piecewise_eq_of_mem _ _ _ hr]
      · refine prod_congr rfl fun r hr => ?_
        rw [piecewise_eq_of_notMem]
        exact fun h' => (mem_sdiff.1 hr).2 (mem_inter.1 h').1
    rw [p, mul_assoc]
    congr 2
    have s : A ∩ Bl ∪ I ∪ T = A ∩ Bl ∪ T ∪ I \ T := by
      ext r; simp only [mem_union, mem_sdiff]; tauto
    change S.M _ _ _ = S.M _ _ _
    rw [s]
    refine S.M_congr _ _ fun r hr => ?_
    by_cases r1 : r ∈ A ∩ Bl
    · rw [piecewise_eq_of_mem _ _ _ (mem_union_left _ r1), piecewise_eq_of_mem _ _ _ r1,
        piecewise_eq_of_mem _ _ _ (mem_union_left _ r1), piecewise_eq_of_mem _ _ _ r1]
    · by_cases r2 : r ∈ T
      · rw [piecewise_eq_of_mem (A ∩ Bl ∪ T) _ _ (mem_union_right _ r2),
          piecewise_eq_of_notMem (A ∩ Bl) w z r1]
        by_cases r3 : r ∈ I
        · rw [piecewise_eq_of_mem _ _ _ (mem_union_right _ r3),
            piecewise_eq_of_notMem _ _ _ r1, piecewise_eq_of_mem _ _ _ (mem_inter.2 ⟨r2, r3⟩)]
        · rw [piecewise_eq_of_notMem _ _ _ (by simp only [mem_union]; tauto)]
      · have r3 : r ∈ I := by
          simp only [mem_union, mem_sdiff] at hr; tauto
        rw [piecewise_eq_of_mem _ _ _ (mem_union_right _ r3), piecewise_eq_of_notMem _ _ _ r1,
          piecewise_eq_of_notMem _ _ _ (fun h' => r2 (mem_inter.1 h').1),
          piecewise_eq_of_notMem _ _ _ (by simp only [mem_union]; tauto)]
  have p0 : 0 ≤ ∏ r ∈ T ∩ I, S.α r (z r) * c r (z r) :=
    prod_nonneg fun r _ => mul_nonneg (S.α0 r _) (c0 r _)
  change |S.E (fun y => ind (∀ r ∈ T ∩ I, y r = z r) * F y) - _| ≤ _
  rw [e1, e2, ← mul_assoc, ← prod_mul_distrib, ← mul_sub, abs_mul, abs_of_nonneg p0]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) p0
  have := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + e) (card_le_card (sdiff_subset : I \ T ⊆ I))
  linarith

/-! ### The choice of one block -/

variable (S A w c Bl)

/-- density of the choice, before normalisation -/
def num (I : Finset R) (φ : (R → L) → ℝ) (y : R → L) : ℝ :=
  (∏ r ∈ I, c r (y r)) * S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y)

variable {S A w c Bl}

lemma num_nonneg (c0 : ∀ r x, 0 ≤ c r x) {φ : (R → L) → ℝ} (φ0 : ∀ y, 0 ≤ φ y) (I : Finset R)
    (y : R → L) : 0 ≤ S.num A w c Bl I φ y :=
  mul_nonneg (prod_nonneg fun r _ => c0 r _) (S.M_nonneg φ0 _ _)

/-- the normalisation -/
lemma num_mean (c0 : ∀ r x, 0 ≤ c r x) {e : ℝ} (e0 : 0 ≤ e) {φ : (R → L) → ℝ}
    (h1 : S.Tested A w c Bl (fun _ => 1) e) (h : S.Tested A w c Bl φ e) {I : Finset R}
    (hI : I ⊆ Bl) (hA : Disjoint I A) :
    |S.E (S.num A w c Bl I φ) - S.M (A ∩ Bl) φ w| ≤ (1 + e) ^ I.card - 1 := by
  refine fill c0 e0 h1 h inter_subset_right (fun r hr => ?_) I hI hA
    (hA.mono_right inter_subset_left)
  exact ⟨fun _ => rfl, fun h' => absurd (mem_inter.1 hr).1 h'⟩

/-- **One block in one round.** The value of a potential after the round, for a block that is not
rejected, against its value before the round. -/
theorem ob_main (c0 : ∀ r x, 0 ≤ c r x) {e : ℝ} (e0 : 0 ≤ e) {φ h : (R → L) → ℝ}
    (φ0 : ∀ y, 0 ≤ φ y) (h0 : ∀ y, 0 ≤ h y)
    (t1 : S.Tested A w c Bl (fun _ => 1) e) (tφ : S.Tested A w c Bl φ e)
    (th : S.Tested A w c Bl (fun y => φ y * h y) e) {I T : Finset R} (hI : I ⊆ Bl)
    (hA : Disjoint I A) (hT : T ⊆ Bl) {z : R → L} (hz : Usable A w c T z) {ξ : ℝ} (ξ0 : 0 ≤ ξ) :
    S.E (fun y => S.num A w c Bl I φ y * (ind (∀ r ∈ T ∩ I, y r = z r)
        * (S.M (A ∩ Bl ∪ I ∪ T) (fun y => φ y * h y)
            ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
          / S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y) + ξ)))
      ≤ (∏ r ∈ T ∩ I, S.α r (z r) * c r (z r))
        * (S.M (A ∩ Bl ∪ T) (fun y => φ y * h y) ((A ∩ Bl).piecewise w z)
            + ((1 + e) ^ I.card - 1)
          + ξ * (S.M (A ∩ Bl ∪ T ∩ I) φ ((A ∩ Bl).piecewise w z) + ((1 + e) ^ I.card - 1))) := by
  have m0 : ∀ y, 0 ≤ φ y * h y := fun y => mul_nonneg (φ0 y) (h0 y)
  have k1 := (abs_le.1 (fill_pin c0 e0 t1 th hI hA hT hz)).2
  have k2 := (abs_le.1 (fill_pin c0 e0 t1 tφ hI hA (inter_subset_left.trans hT)
    (hz.mono (inter_subset_left : T ∩ I ⊆ T)))).2
  have s1 : T ∩ I ∩ I = T ∩ I := by ext; simp
  have s2 : A ∩ Bl ∪ I ∪ T ∩ I = A ∩ Bl ∪ I := by ext; simp only [mem_union, mem_inter]; tauto
  rw [s1, s2] at k2
  have k2' : S.E (fun y => ind (∀ r ∈ T ∩ I, y r = z r) * S.num A w c Bl I φ y)
      ≤ (∏ r ∈ T ∩ I, S.α r (z r) * c r (z r))
        * (S.M (A ∩ Bl ∪ T ∩ I) φ ((A ∩ Bl).piecewise w z) + ((1 + e) ^ I.card - 1)) := by
    rw [mul_add]
    refine le_trans (le_of_eq ?_) (sub_le_iff_le_add'.1 k2)
    congr 1; funext y
    unfold num
    congr 2
    refine S.M_congr _ _ fun r hr => ?_
    rw [piecewise_eq_of_mem (A ∩ Bl ∪ I) _ _ hr]
  calc _ ≤ S.E (fun y => ind (∀ r ∈ T ∩ I, y r = z r) * ((∏ r ∈ I, c r (y r))
          * S.M (A ∩ Bl ∪ I ∪ T) (fun y => φ y * h y)
            ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z))
          + ξ * (ind (∀ r ∈ T ∩ I, y r = z r) * S.num A w c Bl I φ y)) := by
        refine S.E_mono fun y => ?_
        have p0 : 0 ≤ ∏ r ∈ I, c r (y r) := prod_nonneg fun r _ => c0 r _
        have a0 := S.M_nonneg φ0 (A ∩ Bl ∪ I) ((A ∩ Bl).piecewise w y)
        have b0 := S.M_nonneg m0 (A ∩ Bl ∪ I ∪ T)
          ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
        unfold num
        set a := S.M (A ∩ Bl ∪ I) φ ((A ∩ Bl).piecewise w y)
        set b := S.M (A ∩ Bl ∪ I ∪ T) (fun y => φ y * h y)
          ((A ∩ Bl ∪ I).piecewise ((A ∩ Bl).piecewise w y) z)
        set p := ∏ r ∈ I, c r (y r)
        have i0 := ind_nonneg (∀ r ∈ T ∩ I, y r = z r)
        set i := ind (∀ r ∈ T ∩ I, y r = z r)
        have hab : a * (b / a) ≤ b := by
          by_cases ha : a = 0
          · rw [ha, zero_mul]; exact b0
          · rw [mul_div_cancel₀ _ ha]
        have := mul_le_mul_of_nonneg_left hab (mul_nonneg i0 p0)
        calc _ = i * p * (a * (b / a)) + ξ * (i * (p * a)) := by ring
          _ ≤ _ := by linarith
    _ = _ := by rw [S.E_add, S.E_smul]
    _ ≤ (∏ r ∈ T ∩ I, S.α r (z r) * c r (z r))
          * (S.M (A ∩ Bl ∪ T) (fun y => φ y * h y) ((A ∩ Bl).piecewise w z)
            + ((1 + e) ^ I.card - 1))
        + ξ * ((∏ r ∈ T ∩ I, S.α r (z r) * c r (z r))
          * (S.M (A ∩ Bl ∪ T ∩ I) φ ((A ∩ Bl).piecewise w z) + ((1 + e) ^ I.card - 1))) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left k2' ξ0)
        linarith
    _ = _ := by ring

end Sys
end
end Thick
