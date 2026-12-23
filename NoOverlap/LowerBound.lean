module

public import NoOverlap.Resource
public import RegularPieces.Permanent

@[expose] public section

/-!
# A lower bound for the count of a system

Rows `i ∈ S` choose either their private part, of mass `r i`, or a slot of a resource `j`, of mass
`x i j`; no resource is chosen twice. The total mass of the choices is `cnt x r S univ`.

`lower_bound` bounds it from below by a product over the resources. It follows from the inequality
`capacity` for matchings: with one more column for the private part of each row, and one more row
for each resource, the probabilities `x i j / 2` become a doubly stochastic matrix.
-/

noncomputable section
open Classical Finset Real RegularPieces
namespace NoOverlap

variable {ι κ : Type*}

/-- The total mass of the choices in the rows `S`, with resources from `T`. -/
def cnt (x : ι → κ → ℝ) (r : ι → ℝ) (S : Finset ι) (T : Finset κ) : ℝ :=
  m x r (fun _ => 1) S T

variable {x : ι → κ → ℝ} {r : ι → ℝ}

theorem cnt_empty (T : Finset κ) : cnt x r ∅ T = 1 := by simp [cnt, m_empty]

theorem cnt_row {S : Finset ι} {i : ι} (hi : i ∈ S) (T : Finset κ) :
    cnt x r S T = r i * cnt x r (S.erase i) T + ∑ k ∈ T, x i k * cnt x r (S.erase i) (T.erase k) :=
  m_row hi T

theorem cnt_congr {x' : ι → κ → ℝ} {r' : ι → ℝ} (S : Finset ι) (T : Finset κ)
    (h : ∀ i ∈ S, ∀ j ∈ T, x i j = x' i j) (hr : ∀ i ∈ S, r i = r' i) :
    cnt x r S T = cnt x' r' S T :=
  m_congr S T h hr fun _ _ => rfl

theorem cnt_nonneg (hx : ∀ i j, 0 ≤ x i j) (hr : ∀ i, 0 ≤ r i) (S : Finset ι) (T : Finset κ) :
    0 ≤ cnt x r S T :=
  m_nonneg hx hr (fun _ => zero_le_one) S T

/-- A resource without slots does not matter. -/
theorem cnt_erase {S : Finset ι} {T : Finset κ} {j : κ} (hS : ∀ i ∈ S, x i j = 0) (hj : j ∈ T) :
    cnt x r S (T.erase j) = cnt x r S T := by
  have h := m_col (w := x) (α := r) (β := fun _ => 1) S hj
  rw [sum_eq_zero fun i hi => by rw [hS i hi, zero_mul], add_zero, one_mul] at h
  exact h.symm

/-! ## The factors of the cells -/

theorem cell_edge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p ^ p)⁻¹ * (p ^ p)⁻¹ * fac (2 * p) p = exp (p * log 2 - cost p) := by
  have h2 : (1 - p) ^ (1 - p) = exp (-cost p) := by
    rcases (sub_nonneg.mpr h1).eq_or_lt with h | h
    · rw [← h]
      simp [cost, ← h]
    · rw [rpow_def_of_pos h, cost, negMulLog]
      congr 1
      ring
  rcases h0.eq_or_lt with h | h
  · subst h
    simp [fac, cost_zero]
  · rw [fac, h2, rpow_def_of_pos h, rpow_def_of_pos (by positivity : 0 < 2 * p),
      log_mul (by norm_num) h.ne', ← exp_neg, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring

theorem cell_private {q r : ℝ} (h0 : 0 ≤ q) (hr : 0 < q → 0 < r) :
    (q ^ q)⁻¹ * (q ^ q)⁻¹ * (r * q) ^ q = exp (q * log (r / q)) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp
  · have := hr h
    rw [rpow_def_of_pos h, rpow_def_of_pos (by positivity : 0 < r * q),
      log_mul this.ne' h.ne', log_div this.ne' h.ne', ← exp_neg, ← exp_add, ← exp_add]
    congr 1
    ring

theorem cell_unused {t : ℝ} (h0 : 0 ≤ t) :
    (t ^ t)⁻¹ * (t ^ t)⁻¹ * (t * 1) ^ t = exp (negMulLog t) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp
  · rw [mul_one, rpow_def_of_pos h, ← exp_neg, ← exp_add, ← exp_add, negMulLog]
    congr 1
    ring

theorem cell_square {p : ℝ} (h0 : 0 ≤ p) : (p ^ p)⁻¹ * (p ^ p)⁻¹ * (p * p) ^ p = 1 := by
  have := (rpow_self_pos h0).ne'
  rw [mul_rpow h0 h0]
  field_simp

/-! ## Additional rows and columns -/

variable [Fintype ι] [Fintype κ]

theorem erase_disjSum {α β : Type*} [DecidableEq (α ⊕ β)] (T : Finset α) (U : Finset β) (k : α) :
    (T.disjSum U).erase (Sum.inl k) = (T.erase k).disjSum U := by
  ext a
  rcases a with a | a <;> simp

/-- `m_insert`, for any decidable equality. -/
theorem m_insert_any {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {w : ι → κ → ℝ} {α : ι → ℝ}
    {β : κ → ℝ} {S : Finset ι} {i : ι} (hi : i ∉ S) (T : Finset κ) :
    m w α β (insert i S) T = α i * m w α β S T + ∑ k ∈ T, w i k * m w α β S (T.erase k) := by
  convert m_insert (w := w) (α := α) (β := β) hi T

/-- The inequality `capacity`, with the factors of each cell collected. -/
theorem capacity_cells {w p : ι → κ → ℝ} (hp : ∀ i j, 0 ≤ p i j) (hr : ∀ i, ∑ j, p i j = 1)
    (hc : ∀ j, ∑ i, p i j = 1) (hw : ∀ i j, 0 ≤ w i j) (hwp : ∀ i j, 0 < p i j → 0 < w i j)
    (F : Finset (ι × κ)) {x y : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j) (hy : ∀ i j, 0 ≤ y i j)
    (hxp : ∀ i j, 0 < p i j → 0 < x i j) (hyp : ∀ i j, 0 < p i j → 0 < y i j) :
    ∏ a, ∏ b, ((p a b ^ p a b)⁻¹ * (p a b ^ p a b)⁻¹ *
      if (a, b) ∈ F then fac (w a b) (p a b) else (x a b * y a b) ^ p a b) ≤ Z w F x y := by
  refine le_of_eq_of_le ?_ (capacity hp hr hc hw hwp F x y hx hy hxp hyp)
  conv_lhs => rw [← Fintype.prod_prod_type', prod_mul_distrib, prod_ite]
  rw [mul_assoc]
  congr 2
  · exact prod_congr (by ext; simp) fun _ _ => rfl
  · exact prod_congr (by ext; simp) fun _ _ => rfl

/-- Additional rows and columns of weight one, without edges, do not matter. -/
theorem m_pad {W : ι ⊕ κ → κ ⊕ ι → ℝ} {α : ι ⊕ κ → ℝ} {β : κ ⊕ ι → ℝ}
    (h1 : ∀ i j, W (Sum.inl i) (Sum.inl j) = x i j) (h2 : ∀ i k, W (Sum.inl i) (Sum.inr k) = 0)
    (h3 : ∀ j k, W (Sum.inr j) k = 0) (h4 : ∀ i, α (Sum.inl i) = r i) (h5 : ∀ j, α (Sum.inr j) = 1)
    (h6 : ∀ k, β k = 1) : m W α β univ univ = cnt x r univ univ := by
  have rows : ∀ U : Finset κ, m W α β (univ.disjSum U) univ = m W α β (univ.disjSum ∅) univ := by
    intro U
    induction U using Finset.induction_on with
    | empty => rfl
    | insert j U hj ih =>
      have e : (univ : Finset ι).disjSum (insert j U) = insert (Sum.inr j) (univ.disjSum U) := by
        ext a
        rcases a with a | a <;> simp
      rw [e, m_insert_any (by simpa using hj), h5, one_mul, ih,
        sum_eq_zero fun k _ => by rw [h3, zero_mul], add_zero]
  have main : ∀ (S : Finset ι) (T : Finset κ),
      m W α β (S.disjSum ∅) (T.disjSum univ) = cnt x r S T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro T
      have e : (∅ : Finset ι).disjSum (∅ : Finset κ) = ∅ := by
        ext a
        rcases a with a | a <;> simp
      rw [e, m_empty, cnt_empty]
      exact prod_eq_one fun k _ => h6 k
    | insert i S hi ih =>
      intro T
      have e : (insert i S).disjSum (∅ : Finset κ) = insert (Sum.inl i) (S.disjSum ∅) := by
        ext a
        rcases a with a | a <;> simp
      rw [e, m_insert_any (by simpa using hi), h4, ih, sum_disjSum]
      simp only [h1, h2, zero_mul, sum_const_zero, add_zero, erase_disjSum, ih]
      exact (m_insert hi T).symm
  rw [← univ_disjSum_univ, rows, ← main, ← univ_disjSum_univ]

/-- **The lower bound**, for all rows. -/
theorem lower_bound_univ {a : ι → ℝ} (hx : ∀ i j, 0 ≤ x i j) (ha : ∀ i, 0 ≤ a i)
    (har : ∀ i, a i ≤ r i) (row : ∀ i, r i + ∑ j, x i j = 2 - a i) (col : ∀ j, ∑ i, x i j ≤ 2) :
    exp (∑ j, gain univ (fun i => x i j / 2) + ∑ i, (r i - a i) / 2 * log 2) ≤
      cnt x r univ univ := by
  let q : ι → ℝ := fun i => (r i + a i) / 2
  let s : κ → ℝ := fun j => ∑ i, x i j / 2
  have hr0 : ∀ i, 0 ≤ r i := fun i => (ha i).trans (har i)
  have q0 : ∀ i, 0 ≤ q i := fun i => by have := ha i; have := hr0 i; simp only [q]; linarith
  have qr : ∀ i, 0 < q i → 0 < r i := fun i h => by
    have := ha i; have := har i; simp only [q] at h; linarith
  have s1 : ∀ j, 0 ≤ 1 - s j := fun j => by
    have := col j
    simp only [s, ← sum_div]
    linarith
  have hq : ∀ i, q i + ∑ j, x i j / 2 = 1 := fun i => by
    have := row i
    simp only [q, ← sum_div]
    linarith
  have hx1 : ∀ i j, x i j / 2 ≤ 1 := fun i j => by
    have h := single_le_sum (f := fun i => x i j) (fun i _ => hx i j) (mem_univ i)
    have := col j
    linarith
  have hx2 : ∀ i j, 0 ≤ x i j / 2 := fun i j => by have := hx i j; linarith
  -- the doubly stochastic matrix
  let p : ι ⊕ κ → κ ⊕ ι → ℝ
    | Sum.inl i, Sum.inl j => x i j / 2
    | Sum.inl i, Sum.inr k => if i = k then q i else 0
    | Sum.inr l, Sum.inl j => if l = j then 1 - s j else 0
    | Sum.inr j, Sum.inr i => x i j / 2
  let w : ι ⊕ κ → κ ⊕ ι → ℝ
    | Sum.inl i, Sum.inl j => x i j
    | _, _ => 1
  let X : ι ⊕ κ → κ ⊕ ι → ℝ
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl i, Sum.inr k => if i = k then r i else 0
    | Sum.inr l, Sum.inl j => if l = j then 1 - s j else 0
    | Sum.inr j, Sum.inr i => x i j / 2
  let Y : ι ⊕ κ → κ ⊕ ι → ℝ
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl i, Sum.inr k => if i = k then q i else 0
    | Sum.inr l, Sum.inl j => if l = j then 1 else 0
    | Sum.inr j, Sum.inr i => x i j / 2
  let F : Finset ((ι ⊕ κ) × (κ ⊕ ι)) := univ.filter fun e => e.1.isLeft ∧ e.2.isLeft
  have cap := capacity_cells (w := w) (p := p)
    (by rintro (i | j) (k | l) <;> simp only [p] <;> try split_ifs
        all_goals first | exact hx2 _ _ | exact q0 _ | exact s1 _ | exact le_rfl)
    (by
      rintro (i | j)
      · simp only [Fintype.sum_sum_type, p, sum_ite_eq, mem_univ, ite_true]
        rw [add_comm]
        exact hq i
      · simp only [Fintype.sum_sum_type, p, sum_ite_eq, mem_univ, ite_true, s]
        ring)
    (by
      rintro (j | i)
      · simp only [Fintype.sum_sum_type, p, sum_ite_eq', mem_univ, ite_true, s]
        ring
      · simp only [Fintype.sum_sum_type, p, sum_ite_eq', mem_univ, ite_true]
        exact hq i)
    (by rintro (i | j) (k | l) <;> simp only [w] <;> first | exact hx _ _ | exact zero_le_one)
    (by
      rintro (i | j) (k | l) h <;> simp only [w, p] at h ⊢ <;>
        first | exact zero_lt_one | linarith)
    F (x := X) (y := Y)
    (by rintro (i | j) (k | l) <;> simp only [X] <;> try split_ifs
        all_goals first | exact hx2 _ _ | exact hr0 _ | exact s1 _ | exact le_rfl |
          exact zero_le_one)
    (by rintro (i | j) (k | l) <;> simp only [Y] <;> try split_ifs
        all_goals first | exact hx2 _ _ | exact q0 _ | exact le_rfl | exact zero_le_one)
    (by
      rintro (i | j) (k | l) h <;> simp only [X, p] at h ⊢
      · exact zero_lt_one
      · split_ifs at h ⊢
        · exact qr _ h
        · exact h
      · exact h
      · exact h)
    (by
      rintro (i | j) (k | l) h <;> simp only [Y, p] at h ⊢
      · exact zero_lt_one
      · exact h
      · split_ifs at h ⊢
        · exact zero_lt_one
        · exact h
      · exact h)
  have hZ : Z w F X Y = cnt x r univ univ := by
    unfold Z
    refine m_pad (fun i j => by simp [F, w]) (fun i k => by simp [F]) (fun j k => by simp [F])
      (fun i => ?_) (fun j => ?_) fun k => ?_
    · simp [Fintype.sum_sum_type, F, X]
    · simp only [Fintype.sum_sum_type, F, X, mem_filter, mem_univ, true_and, Sum.isLeft_inr,
        Bool.false_eq_true, false_and, ite_false, sum_ite_eq, ite_true, s]
      ring
    · rcases k with j | i
      · simp [Fintype.sum_sum_type, F, Y]
      · simp only [Fintype.sum_sum_type, F, Y, mem_filter, mem_univ, Sum.isLeft_inr,
          Bool.false_eq_true, and_false, ite_false, sum_ite_eq', ite_true]
        exact hq i
  rw [hZ] at cap
  refine le_trans ?_ cap
  -- the factors, cell by cell
  have d1 : ∀ i : ι, ∏ k : ι, (((if i = k then q i else 0) ^ (if i = k then q i else 0))⁻¹ *
      ((if i = k then q i else 0) ^ (if i = k then q i else 0))⁻¹ *
      ((if i = k then r i else 0) * (if i = k then q i else 0)) ^ (if i = k then q i else 0)) =
      exp (q i * log (r i / q i)) := by
    intro i
    rw [prod_eq_single i (fun k _ h => by simp [h.symm]) (by simp)]
    simp only [ite_true]
    exact cell_private (q0 i) (qr i)
  have d2 : ∀ l : κ, ∏ j : κ, (((if l = j then 1 - s j else 0) ^ (if l = j then 1 - s j else 0))⁻¹ *
      ((if l = j then 1 - s j else 0) ^ (if l = j then 1 - s j else 0))⁻¹ *
      ((if l = j then 1 - s j else 0) * (if l = j then 1 else 0)) ^
        (if l = j then 1 - s j else 0)) = exp (cost (s l)) := by
    intro l
    rw [prod_eq_single l (fun k _ h => by simp [h.symm]) (by simp)]
    simp only [ite_true]
    exact cell_unused (s1 l)
  have value : (∏ a, ∏ b, ((p a b ^ p a b)⁻¹ * (p a b ^ p a b)⁻¹ *
      if (a, b) ∈ F then fac (w a b) (p a b) else (X a b * Y a b) ^ p a b)) =
      exp ((∑ i, ∑ j, (x i j / 2 * log 2 - cost (x i j / 2)) + ∑ i, q i * log (r i / q i)) +
        ∑ j, cost (s j)) := by
    have e1 : ∀ i j, (((x i j / 2) ^ (x i j / 2))⁻¹ * ((x i j / 2) ^ (x i j / 2))⁻¹ *
        fac (x i j) (x i j / 2)) = exp (x i j / 2 * log 2 - cost (x i j / 2)) := fun i j => by
      rw [← cell_edge (hx2 i j) (hx1 i j)]
      congr 2
      ring
    have e2 : ∀ i j, ((x i j / 2) ^ (x i j / 2))⁻¹ * ((x i j / 2) ^ (x i j / 2))⁻¹ *
        (x i j / 2 * (x i j / 2)) ^ (x i j / 2) = 1 := fun i j => cell_square (hx2 i j)
    simp only [Fintype.prod_sum_type, F, mem_filter, mem_univ, true_and, Sum.isLeft_inl,
      Sum.isLeft_inr, Bool.false_eq_true, and_false, false_and, and_self, ite_true, ite_false, p, w,
      X, Y, e1, e2, d1, d2, prod_const_one, mul_one]
    simp only [prod_mul_distrib, exp_add, exp_sum]
  refine le_of_le_of_eq (exp_le_exp.mpr ?_) (value.symm.trans (by congr!))
  have pr : ∀ i, (r i - a i) / 2 * log 2 ≤ q i * log (r i / q i) := by
    intro i
    rcases (q0 i).eq_or_lt with h | h
    · have : r i - a i = 0 := by
        have := ha i; have := hr0 i; simp only [q] at h; linarith
      rw [this, ← h]
      simp
    · have h1 : (r i - a i) / 2 / q i ≤ 1 := by
        rw [div_le_one h]
        simp only [q]
        linarith [ha i]
      have h2 := chord (c := 2) (by norm_num)
        (div_nonneg (by linarith [har i] : 0 ≤ (r i - a i) / 2) h.le) h1
      have h3 : 1 - (r i - a i) / 2 / q i + (r i - a i) / 2 / q i * 2 = r i / q i := by
        field_simp
        simp only [q]
        ring
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 h.le
      have h5 : q i * ((r i - a i) / 2 / q i * log 2) = (r i - a i) / 2 * log 2 := by
        field_simp
      linarith
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => pr i
  have h2 : ∑ j, gain univ (fun i => x i j / 2) =
      ∑ i, ∑ j, (x i j / 2 * log 2 - cost (x i j / 2)) + ∑ j, cost (s j) := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [gain, sum_sub_distrib, sum_mul]
  linarith

/-- **The lower bound**, for the rows `S`. -/
theorem lower_bound {a : ι → ℝ} {S : Finset ι} (hx : ∀ i j, 0 ≤ x i j) (ha : ∀ i, 0 ≤ a i)
    (har : ∀ i, a i ≤ r i) (row : ∀ i ∈ S, r i + ∑ j, x i j = 2 - a i)
    (col : ∀ j, ∑ i ∈ S, x i j ≤ 2) :
    exp (∑ j, gain S (fun i => x i j / 2) + ∑ i ∈ S, (r i - a i) / 2 * log 2) ≤
      cnt x r S univ := by
  -- the other rows get a private part of mass one
  let x' : ι → κ → ℝ := fun i j => if i ∈ S then x i j else 0
  let r' : ι → ℝ := fun i => if i ∈ S then r i else 1
  let a' : ι → ℝ := fun i => if i ∈ S then a i else 1
  have h := lower_bound_univ (x := x') (r := r') (a := a')
    (fun i j => by simp only [x']; split_ifs <;> simp [hx])
    (fun i => by simp only [a']; split_ifs <;> simp [ha])
    (fun i => by simp only [a', r']; split_ifs <;> simp [har])
    (fun i => by
      by_cases hi : i ∈ S
      · simpa [x', r', a', hi] using row i hi
      · simp only [x', r', a', hi, ite_false, sum_const_zero]
        norm_num)
    (fun j => by simpa [x', sum_ite_mem] using col j)
  have h1 : ∀ U : Finset ι, Disjoint S U → cnt x' r' (S ∪ U) univ = cnt x' r' S univ := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      intro hd
      rw [disjoint_insert_right] at hd
      have hiU : i ∉ S ∪ U := by simp [hd.1, hi]
      rw [union_insert, cnt_row (mem_insert_self i _), erase_insert hiU, ih hd.2]
      simp [x', r', hd.1]
  have h2 : cnt x' r' univ univ = cnt x r S univ := by
    rw [← union_compl S, h1 _ disjoint_compl_right]
    exact cnt_congr S univ (fun i hi j _ => by simp [x', hi]) fun i hi => by simp [r', hi]
  have h3 : ∀ j, gain univ (fun i => x' i j / 2) = gain S (fun i => x i j / 2) := by
    intro j
    have e : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (x' i j / 2) = ∑ i ∈ S, f (x i j / 2) := by
      intro f hf
      rw [← sum_subset (subset_univ S) fun i _ hi => by simp [x', hi, hf]]
      exact sum_congr rfl fun i hi => by simp [x', hi]
    unfold gain
    rw [e cost cost_zero, e (fun u => u) rfl]
  have h4 : ∑ i, (r' i - a' i) / 2 * log 2 = ∑ i ∈ S, (r i - a i) / 2 * log 2 := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by simp [r', a', hi]]
    exact sum_congr rfl fun i hi => by simp [r', a', hi]
  rw [h2, h4] at h
  simpa only [h3] using h

end NoOverlap
