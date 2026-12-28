import Link

/-!
# Systems of rows and means over words

A system has rows `I`, one label type `L`, row weights `α` (probabilities, zeros allowed) and
conflicts between labels of different rows. Every label forbids at most half of the other rows
in total. `E` is the mean over words `I → L` for the product weight. `M T F y` is the mean of `F`
given the values of `y` on the rows in `T`. `en T F w` is `2^(-|T|)` times the weighted square mean
of `M T F`.
-/

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

structure Sys (I L : Type*) [Fintype I] [Fintype L] where
  α : I → L → ℝ
  α0 : ∀ i x, 0 ≤ α i x
  α1 : ∀ i, ∑ x, α i x = 1
  C : I → L → I → L → Prop
  symm : ∀ i x j y, C i x j y → C j y i x
  irr : ∀ i x y, ¬ C i x i y
  load : ∀ i x, ∑ j, ∑ y, α j y * (if C i x j y then 1 else 0) ≤ 1 / 2

namespace Sys
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] (S : Sys I L)

/-- mass of the labels of row `j` in conflict with the label `x` of row `i` -/
def ld (i : I) (x : L) (j : I) : ℝ := ∑ y, S.α j y * (if S.C i x j y then 1 else 0)

omit [DecidableEq I] in
lemma ld0 (i : I) (x : L) (j : I) : 0 ≤ S.ld i x j :=
  sum_nonneg fun y _ => mul_nonneg (S.α0 j y) (by split_ifs <;> norm_num)

omit [DecidableEq I] in
lemma ld_le (i : I) (x : L) (j : I) : S.ld i x j ≤ 1 / 2 :=
  (single_le_sum (f := fun j => S.ld i x j) (fun j _ => S.ld0 i x j) (mem_univ j)).trans
    (S.load i x)

/-- the link between two rows -/
def link (i j : I) : Link L L where
  α := S.α i
  β := S.α j
  C := fun x y => S.C i x j y
  α0 := S.α0 i
  β0 := S.α0 j
  α1 := S.α1 i
  β1 := S.α1 j
  hu := fun x => S.ld_le i x j
  hv := fun y => by
    have h := S.ld_le j y i
    unfold ld at h
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
    congr 1
    by_cases hC : S.C i x j y
    · simp [hC, S.symm _ _ _ _ hC]
    · have : ¬ S.C j y i x := fun h' => hC (S.symm _ _ _ _ h')
      simp [hC, this]

omit [DecidableEq I] in
lemma link_u (i j : I) (x : L) : (S.link i j).u x = S.ld i x j := rfl

omit [DecidableEq I] in
lemma link_v (i j : I) (y : L) : (S.link i j).v y = S.ld j y i := by
  unfold Link.v Link.B ld link
  refine sum_congr rfl fun x _ => ?_
  simp only
  congr 1
  by_cases hC : S.C i x j y
  · simp [hC, S.symm _ _ _ _ hC]
  · have : ¬ S.C j y i x := fun h' => hC (S.symm _ _ _ _ h')
    simp [hC, this]

/-- what remains of the capacity 1/2 of the label `x` of row `i` after the rows in `A` -/
def free (A : Finset I) (i : I) (x : L) : ℝ := 1 / 2 - ∑ j ∈ A, S.ld i x j

omit [DecidableEq I] in
lemma free0 (A : Finset I) (i : I) (x : L) : 0 ≤ S.free A i x := by
  have h : ∑ j ∈ A, S.ld i x j ≤ ∑ j, S.ld i x j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun j _ _ => S.ld0 i x j
  have h' : ∑ j, S.ld i x j ≤ 1 / 2 := S.load i x
  unfold free; linarith

omit [DecidableEq I] in
lemma free_le (A : Finset I) (i : I) (x : L) : S.free A i x ≤ 1 / 2 := by
  have := sum_nonneg fun j (_ : j ∈ A) => S.ld0 i x j
  unfold free; linarith

lemma free_insert {A : Finset I} {l : I} (hl : l ∉ A) (i : I) (x : L) :
    S.free (insert l A) i x = S.free A i x - S.ld i x l := by
  unfold free; rw [sum_insert hl]; ring

/-! ### Means over words -/

/-- product weight of a word -/
def wt (z : I → L) : ℝ := ∏ i, S.α i (z i)

/-- mean over words -/
def E (G : (I → L) → ℝ) : ℝ := ∑ z, S.wt z * G z

omit [DecidableEq I] in
lemma wt0 (z : I → L) : 0 ≤ S.wt z := prod_nonneg fun i _ => S.α0 i _

lemma wt_sum : ∑ z, S.wt z = 1 := by
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset L)) (fun i x => S.α i x)
  simp only [S.α1, prod_const_one, Fintype.piFinset_univ] at h
  exact h.symm

lemma wt_update (z : I → L) (i : I) (x : L) :
    S.wt (update z i x) * S.α i (z i) = S.wt z * S.α i x := by
  unfold wt
  rw [← mul_prod_erase univ (fun j => S.α j (update z i x j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => S.α j (z j)) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, S.α j (update z i x j) = ∏ j ∈ univ.erase i, S.α j (z j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [this, update_self]; ring

/-- One coordinate can be averaged first. -/
lemma E_update (i : I) (G : (I → L) → ℝ) :
    S.E G = S.E fun z => ∑ x, S.α i x * G (update z i x) := by
  have e : Function.Involutive (fun q : (I → L) × L => (update q.1 i q.2, q.1 i)) := by
    rintro ⟨z, x⟩
    simp
  have h := Equiv.sum_comp e.toPerm (fun q : (I → L) × L => S.wt q.1 * S.α i q.2 * G q.1)
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type] at h
  unfold E
  calc ∑ z, S.wt z * G z = ∑ z, ∑ x, S.wt z * S.α i x * G z := by
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_mul, ← mul_sum, S.α1, mul_one]
    _ = _ := h.symm
    _ = _ := by
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [S.wt_update]; ring

lemma E_mono {G G' : (I → L) → ℝ} (h : ∀ z, G z ≤ G' z) : S.E G ≤ S.E G' :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (S.wt0 z)

lemma E0 {G : (I → L) → ℝ} (h : ∀ z, 0 ≤ G z) : 0 ≤ S.E G :=
  sum_nonneg fun z _ => mul_nonneg (S.wt0 z) (h z)

lemma E_const (c : ℝ) : S.E (fun _ => c) = c := by
  unfold E; rw [← sum_mul, S.wt_sum, one_mul]

lemma E_add (G G' : (I → L) → ℝ) : S.E (fun z => G z + G' z) = S.E G + S.E G' := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_smul (c : ℝ) (G : (I → L) → ℝ) : S.E (fun z => c * G z) = c * S.E G := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun z _ => by ring

lemma E_sum (i : I) (G : L → (I → L) → ℝ) :
    S.E (fun z => ∑ x, S.α i x * G x z) = ∑ x, S.α i x * S.E (G x) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

lemma E_row (i : I) (g : L → ℝ) : S.E (fun z => g (z i)) = ∑ x, S.α i x * g x := by
  rw [S.E_update i]
  simp only [update_self]
  exact S.E_const _

/-- the mean of `F` given the rows in `T` -/
def M (T : Finset I) (F : (I → L) → ℝ) (y : I → L) : ℝ := S.E fun z => F (T.piecewise y z)

/-- `F` depends only on the rows in `A` -/
def Dep (A : Finset I) (F : (I → L) → ℝ) : Prop :=
  ∀ z z' : I → L, (∀ i ∈ A, z i = z' i) → F z = F z'

lemma M_nonneg {F : (I → L) → ℝ} (hF : ∀ z, 0 ≤ F z) (T : Finset I) (y : I → L) :
    0 ≤ S.M T F y := S.E0 fun _ => hF _

lemma M_erase {A : Finset I} {F : (I → L) → ℝ} (hF : Dep A F) {l : I} (hl : l ∉ A)
    (T : Finset I) (y : I → L) : S.M T F y = S.M (T.erase l) F y := by
  unfold M; congr 1; funext z
  refine hF _ _ fun i hi => ?_
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  by_cases h : i ∈ T
  · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hil, h⟩)]
  · rw [piecewise_eq_of_notMem _ _ _ h,
      piecewise_eq_of_notMem _ _ _ fun h' => h (mem_of_mem_erase h')]

lemma M_update {T : Finset I} {l : I} (hl : l ∉ T) (F : (I → L) → ℝ) (y : I → L) (x : L) :
    S.M T F (update y l x) = S.M T F y := by
  unfold M; congr 1; funext z; congr 1; funext i
  by_cases h : i ∈ T
  · have hil : i ≠ l := fun h' => hl (h' ▸ h)
    rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h, update_of_ne hil]
  · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h]

/-- Averaging a hidden row `p` separately. -/
lemma M_split {R : Finset I} {p : I} (hp : p ∉ R) (F : (I → L) → ℝ) (y : I → L) :
    S.M R F y = ∑ x, S.α p x * S.M (insert p R) F (update y p x) := by
  unfold M
  rw [S.E_update p, S.E_sum]
  refine sum_congr rfl fun x _ => ?_
  congr 2; funext z; congr 1; funext i
  by_cases h : i = p
  · subst h
    rw [piecewise_eq_of_notMem _ _ _ hp, piecewise_eq_of_mem _ _ _ (mem_insert_self _ _),
      update_self, update_self]
  · by_cases h' : i ∈ R
    · rw [piecewise_eq_of_mem _ _ _ h', piecewise_eq_of_mem _ _ _ (mem_insert_of_mem h'),
        update_of_ne h]
    · rw [piecewise_eq_of_notMem _ _ _ h',
        piecewise_eq_of_notMem _ _ _ (by simp [h, h']), update_of_ne h]

/-- the energy of the rows `T` for the density `F` and row weights `w` -/
def en (T : Finset I) (F : (I → L) → ℝ) (w : I → L → ℝ) : ℝ :=
  (1 / 2) ^ T.card * S.E fun y => S.M T F y ^ 2 * ∏ r ∈ T, w r (y r)

end Sys
end
end Thick
