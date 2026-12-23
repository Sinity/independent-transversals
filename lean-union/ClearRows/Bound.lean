module

public import ClearRows.Tangent
public import FreeSets.Equality
public import FreeSets.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean number of rows without a conflict

The labels are pairs `(i, v)`. A label `x` meets no conflict with probability
`clear x = ∏ j, (1 - mass x j)`, where `mass x j` is the weight of its neighbours in the row `j`. By
the union condition `mass x j ≤ 1 - deg y` for every neighbour `y` in this row. This bounds the
sum of `log (clear x)` by a sum over the labels `y` that depends on `deg y` only, and Jensen's
inequality does the rest.
-/

@[expose] public section

open Finset Real

namespace ClearRows

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
  {μ : I → V → ℝ} {nonneg : ∀ i v, 0 ≤ μ i v} {sum_one : ∀ i, ∑ v, μ i v = 1}
  {G : SimpleGraph (I × V)} {row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1}

local notation "n" => (Fintype.card I : ℝ)
local notation "S" => FreeSets.ofGraph μ nonneg sum_one G row_ne

/-- The weight of the neighbours of `x` in the row `j`. -/
noncomputable def mass (T : FreeSets.System I (I × V)) (x : I × V) (j : I) : ℝ :=
  ∑ b, T.w (j, b) * T.con x (j, b)

/-- The probability that `x` meets no conflict. -/
noncomputable def clear (T : FreeSets.System I (I × V)) (x : I × V) : ℝ := ∏ j, (1 - mass T x j)

lemma same_eq_ite (p q : I × V) : (S).same p q = if p.1 = q.1 then 1 else 0 := by
  by_cases h : p.1 = q.1 <;> simp [FreeSets.System.same, FreeSets.System.s, FreeSets.ofGraph, h]

lemma mass_eq_part (x : I × V) (j : I) (b : V) : mass S x j = (S).part x (j, b) := by
  change ∑ c, (S).w (j, c) * (S).con x (j, c) =
    ∑ r : I × V, (S).w r * ((S).con x r * (S).same (j, b) r)
  rw [Fintype.sum_prod_type, sum_eq_single j (fun k _ h ↦ by simp [same_eq_ite, h.symm]) (by simp)]
  simp [same_eq_ite]

lemma mass_nonneg (x : I × V) (j : I) : 0 ≤ mass S x j :=
  sum_nonneg fun _ _ ↦ mul_nonneg ((S).nonneg _) ((S).con_nonneg _ _)

lemma mass_self (x : I × V) : mass S x x.1 = 0 := by
  rw [mass_eq_part x x.1 x.2, FreeSets.System.part, FreeSets.System.avg_eq_zero]
  exact (S).con_mul_same x

/-- Both ends of a conflict of positive weight. -/
lemma union_bounds (hS : (S).Union) {x y : I × V} (hx : 0 < (S).w x) (hxy : (S).con x y = 1) :
    0 < (S).deg y ∧ mass S x y.1 ≤ 1 - (S).deg y := by
  have hyx : (S).con y x = 1 := by rw [(S).con_comm, hxy]
  constructor
  · have := single_le_sum (f := fun z ↦ (S).w z * (S).con y z)
      (fun z _ ↦ mul_nonneg ((S).nonneg z) ((S).con_nonneg y z)) (mem_univ x)
    rw [hyx, mul_one] at this
    exact hx.trans_le this
  · have h1 := (S).deg_add y x
    rw [mass_eq_part x y.1 y.2]
    linarith [(S).lone_nonneg y x, hS y x hyx]

lemma deg_lt_one (hS : (S).Union) {y : I × V} (hy : 0 < (S).w y) : (S).deg y < 1 := by
  by_contra! h
  obtain ⟨x, hx, hxy⟩ : ∃ x, 0 < (S).w x ∧ (S).con y x = 1 := by
    by_contra! h1
    have : (S).deg y = 0 := by
      refine sum_eq_zero fun x _ ↦ ?_
      rcases ((S).nonneg x).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul]
      · rw [((S).con_eq y x).resolve_right (h1 x h2), mul_zero]
    linarith
  have hxy' : (S).con x y = 1 := by rw [(S).con_comm, hxy]
  have h1 := (union_bounds hS hx hxy').2
  have h2 : (S).w y ≤ mass S x y.1 := by
    have h3 : (S).w y * (S).con x y ≤ mass S x y.1 :=
      single_le_sum (f := fun b ↦ (S).w (y.1, b) * (S).con x (y.1, b))
        (fun b _ ↦ mul_nonneg ((S).nonneg _) ((S).con_nonneg _ _)) (mem_univ y.2)
    rwa [hxy', mul_one] at h3
  linarith

/-- The bound for one factor. -/
lemma log_factor (hS : (S).Union) {x : I × V} (hx : 0 < (S).w x) (j : I) :
    mass S x j < 1 ∧ ∑ b, (S).w (j, b) * ((S).con x (j, b) *
      (log ((S).deg (j, b)) / (1 - (S).deg (j, b)))) ≤ log (1 - mass S x j) := by
  set m := mass S x j with hm
  have hm0 : 0 ≤ m := mass_nonneg x j
  rcases hm0.eq_or_lt with h0 | h0
  · refine ⟨h0 ▸ one_pos, ?_⟩
    rw [← h0, sub_zero, log_one]
    refine (sum_eq_zero fun b _ ↦ ?_).le
    have := (sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg ((S).nonneg _) ((S).con_nonneg _ _)).mp (hm.symm.trans h0.symm) b (mem_univ b)
    rw [← mul_assoc, this, zero_mul]
  have key : ∀ b, 0 < (S).w (j, b) → (S).con x (j, b) = 1 →
      m < 1 ∧ m * (log ((S).deg (j, b)) / (1 - (S).deg (j, b))) ≤ log (1 - m) := by
    intro b hb hxb
    obtain ⟨h1, h2⟩ := union_bounds hS hx hxb
    exact ⟨by linarith, mul_log_div_le h1 (deg_lt_one hS hb) hm0 h2⟩
  have hm1 : m < 1 := by
    obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero (hm ▸ h0.ne')
    have h1 : 0 < (S).w (j, b) := lt_of_le_of_ne ((S).nonneg _) fun h ↦ hb (by rw [← h, zero_mul])
    exact (key b h1 (((S).con_eq _ _).resolve_left fun h ↦ hb (by rw [h, mul_zero]))).1
  refine ⟨hm1, le_of_mul_le_mul_left ?_ h0⟩
  calc m * ∑ b, (S).w (j, b) * ((S).con x (j, b) *
        (log ((S).deg (j, b)) / (1 - (S).deg (j, b))))
      = ∑ b, (S).w (j, b) * (S).con x (j, b) *
        (m * (log ((S).deg (j, b)) / (1 - (S).deg (j, b)))) := by
        rw [mul_sum]; exact sum_congr rfl fun b _ ↦ by ring
    _ ≤ ∑ b, (S).w (j, b) * (S).con x (j, b) * log (1 - m) := by
        refine sum_le_sum fun b _ ↦ ?_
        rcases ((S).nonneg (j, b)).eq_or_lt with h1 | h1
        · simp [← h1]
        rcases (S).con_eq x (j, b) with h2 | h2
        · simp [h2]
        · exact mul_le_mul_of_nonneg_left (key b h1 h2).2 (by rw [h2, mul_one]; exact h1.le)
    _ = m * log (1 - m) := by rw [← sum_mul]; rfl

lemma clear_pos (hS : (S).Union) {x : I × V} (hx : 0 < (S).w x) : 0 < clear S x :=
  prod_pos fun j _ ↦ sub_pos.mpr (log_factor hS hx j).1

lemma int_mono_pos {f g : I × V → ℝ} (h : ∀ x, 0 < (S).w x → f x ≤ g x) :
    (S).int f ≤ (S).int g := by
  refine sum_le_sum fun x _ ↦ ?_
  rcases ((S).nonneg x).eq_or_lt with h1 | h1
  · simp [← h1]
  · exact mul_le_mul_of_nonneg_left (h x h1) h1.le

/-- The sum of the logarithms. -/
lemma int_cost_le (hS : (S).Union) :
    (S).int (fun y ↦ (S).deg y * log ((S).deg y) / (1 - (S).deg y)) ≤
      (S).int fun x ↦ log (clear S x) := by
  have h1 := (S).edges_right fun y ↦ log ((S).deg y) / (1 - (S).deg y)
  have h2 : (S).int (fun y ↦ (S).deg y * log ((S).deg y) / (1 - (S).deg y)) =
      (S).int fun y ↦ (S).deg y * (log ((S).deg y) / (1 - (S).deg y)) :=
    FreeSets.System.int_congr fun y ↦ mul_div_assoc _ _ _
  rw [h2, ← h1]
  refine int_mono_pos fun x hx ↦ ?_
  rw [clear, log_prod fun j _ ↦ (sub_pos.mpr (log_factor hS hx j).1).ne']
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ ↦ (log_factor hS hx j).2)
  exact Fintype.sum_prod_type _

/-- **The bound**, and what equality says. -/
theorem le_int_clear (hS : (S).Union) (hn : 2 ≤ Fintype.card I) :
    n * (1 - 1 / n) ^ (Fintype.card I - 1) ≤ (S).int (clear S) ∧
      ((S).int (clear S) = n * (1 - 1 / n) ^ (Fintype.card I - 1) → (S).Classes) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < n := by linarith
  set q := 1 - 1 / n with hq
  have hnq : n * q = n - 1 := by rw [hq]; field_simp
  have hq0 : 0 < q := by nlinarith
  have hq1 : q < 1 := by rw [hq]; linarith [one_div_pos.mpr n0]
  have hq2 : q / (1 - q) = n - 1 := by
    rw [show 1 - q = 1 / n by rw [hq]; ring, div_div_eq_mul_div, div_one, mul_comm, hnq]
  have hlogq : q * log q / (1 - q) = (n - 1) * log q := by rw [← hq2]; ring
  have hpow : q ^ (Fintype.card I - 1) = exp ((n - 1) * log q) := by
    rw [show n - 1 = ((Fintype.card I - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one], exp_natCast_mul, exp_log hq0]
  set Q := q ^ (Fintype.card I - 1) with hQ
  have hQ0 : 0 < Q := by positivity
  have ht := (S).int_deg_le hS (by omega)
  -- Jensen's inequality for the exponential function
  have h1 : Q * (n + ((S).int (fun x ↦ log (clear S x)) - n * ((n - 1) * log q))) ≤
      (S).int (clear S) := by
    have h2 : (S).int (fun x ↦ Q * (1 + (log (clear S x) - (n - 1) * log q))) =
        Q * (n + ((S).int (fun x ↦ log (clear S x)) - n * ((n - 1) * log q))) := by
      rw [FreeSets.System.int_mul, FreeSets.System.int_add, FreeSets.System.int_sub,
        FreeSets.System.int_const, FreeSets.System.int_const, mul_one]
    rw [← h2]
    refine int_mono_pos fun x hx ↦ ?_
    calc _ ≤ Q * exp (log (clear S x) - (n - 1) * log q) := by
          gcongr; linarith [add_one_le_exp (log (clear S x) - (n - 1) * log q)]
      _ = _ := by rw [hpow, ← exp_add, add_sub_cancel, exp_log (clear_pos hS hx)]
  -- the tangent
  let gap : I × V → ℝ := fun y ↦ (S).deg y * log ((S).deg y) / (1 - (S).deg y) -
    (q * log q / (1 - q) + slope q * ((S).deg y - q))
  have hgap : ∀ y, 0 < (S).w y → 0 ≤ gap y := fun y hy ↦
    sub_nonneg.mpr (tangent_le hq0 hq1 ((S).deg_nonneg y) (deg_lt_one hS hy))
  have h3 : (S).int gap = (S).int (fun y ↦ (S).deg y * log ((S).deg y) / (1 - (S).deg y)) -
      (n * ((n - 1) * log q) + slope q * ((S).int (S).deg - (n - 1))) := by
    rw [FreeSets.System.int_sub, FreeSets.System.int_add, FreeSets.System.int_mul,
      FreeSets.System.int_sub, FreeSets.System.int_const, FreeSets.System.int_const, hlogq, hnq]
  have h4 : 0 ≤ (S).int gap := by
    have := int_mono_pos (f := fun _ ↦ 0) hgap
    simpa [FreeSets.System.int] using this
  have h5 : 0 ≤ slope q * ((S).int (S).deg - (n - 1)) :=
    mul_nonneg_of_nonpos_of_nonpos (slope_neg hq0 hq1).le (by linarith)
  have h6 := int_cost_le hS
  have h7 : 0 ≤ (S).int (fun x ↦ log (clear S x)) - n * ((n - 1) * log q) := by linarith
  have h8 := mul_nonneg hQ0.le h7
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have h9 : (S).int gap = 0 := by
    have : Q * ((S).int (fun x ↦ log (clear S x)) - n * ((n - 1) * log q)) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this hQ0
    linarith
  have hdeg : ∀ y, 0 < (S).w y → (S).deg y = q := fun y hy ↦ by
    by_contra hne
    have h10 := FreeSets.System.eq_zero_of_int hgap h9 hy
    have h11 := tangent_lt hq0 hq1 ((S).deg_nonneg y) (deg_lt_one hS hy) hne
    exact (sub_pos.mpr h11).ne' h10
  have hint : (S).int (S).deg = n - 1 := by
    rw [FreeSets.System.int_congr_pos hdeg, FreeSets.System.int_const, hnq]
  have hvar : (S).variance = 0 := by
    have h12 : ∀ y, 0 < (S).w y → ((S).deg y - (S).int (S).deg / n) ^ 2 = 0 := fun y hy ↦ by
      rw [hdeg y hy, hint, ← hnq, mul_div_cancel_left₀ _ n0.ne', sub_self, zero_pow two_ne_zero]
    rw [FreeSets.System.variance, FreeSets.System.int_congr_pos h12, FreeSets.System.int_const,
      mul_zero]
  have hmul := (S).int_deg_mul (by omega)
  have hsp : 0 ≤ (S).int (S).spread :=
    FreeSets.System.int_nonneg ((S).spread_nonneg (by omega))
  rw [hint, hvar, sub_self, mul_zero, mul_zero, zero_add] at hmul
  have hsum := (mul_eq_zero.mp hmul.symm).resolve_left (by linarith)
  have hg := (S).gaps_nonneg hS
  have hl := (S).lones_nonneg
  exact .of_eq hS (by omega) ⟨hint, hvar, by linarith, by linarith⟩

/-- Equal classes attain the bound. -/
theorem int_clear_of_classes (h : (S).Classes) :
    (S).int (clear S) = n * (1 - 1 / n) ^ (Fintype.card I - 1) := by
  have h1 : ∀ x, 0 < (S).w x → clear S x = (1 - 1 / n) ^ (Fintype.card I - 1) := by
    intro x hx
    rw [clear, ← mul_prod_erase univ _ (mem_univ x.1), mass_self, sub_zero, one_mul,
      ← card_univ (α := I), ← card_erase_of_mem (mem_univ x.1), ← prod_const]
    refine prod_congr rfl fun j hj ↦ ?_
    obtain ⟨b, hb⟩ : ∃ b, 0 < (S).w (j, b) := by
      by_contra! h2
      have : ∑ b, μ j b ≤ 0 := sum_nonpos fun b _ ↦ h2 b
      linarith [sum_one j]
    rw [mass_eq_part x j b, h.part_eq x (j, b) hx hb (by
      simp [same_eq_ite, (ne_of_mem_erase hj).symm])]
    rfl
  rw [FreeSets.System.int_congr_pos h1, FreeSets.System.int_const]

open scoped Classical in
/-- The mean number of rows without a conflict is the sum of the probabilities `clear`. -/
theorem sum_clear_eq :
    ∑ x : I → V, (∏ i, μ i (x i)) * (#{i | ∀ j, ¬ G.Adj (i, x i) (j, x j)} : ℝ) =
      (S).int (clear S) := by
  have hcon (p q : I × V) : (S).con p q = if G.Adj p q then 1 else 0 := by
    by_cases h : G.Adj p q <;> simp [FreeSets.System.con, FreeSets.System.e, FreeSets.ofGraph, h]
  -- one row `i` with the label `a`
  have key (i : I) (a : V) : μ i a * clear S (i, a) =
      ∑ x : I → V, if x i = a then
        (∏ j, μ j (x j)) * (if ∀ j, ¬ G.Adj (i, x i) (j, x j) then 1 else 0) else 0 := by
    have h1 : ∀ j, (∑ b, if j = i → b = a then μ j b * (1 - (S).con (i, a) (j, b)) else 0) =
        (if j = i then μ i a else 1) * (1 - mass S (i, a) j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        have : (S).con (j, a) (j, a) = 0 := by simp [hcon]
        rw [mass_self (nonneg := nonneg) (sum_one := sum_one) (row_ne := row_ne) (j, a)]
        simp [this]
      · have h2 : mass S (i, a) j = ∑ b, μ j b * (S).con (i, a) (j, b) := rfl
        simp only [hj, false_imp_iff, ite_true, ite_false, mul_sub, mul_one, sum_sub_distrib,
          sum_one, one_mul, h2]
    have h3 : μ i a * clear S (i, a) =
        ∏ j, ∑ b, if j = i → b = a then μ j b * (1 - (S).con (i, a) (j, b)) else 0 := by
      simp only [h1, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rfl
    rw [h3, Fintype.prod_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx hadj
    · rw [mul_one]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (by rintro rfl; exact hx), hcon, ite_eq_right (hx ▸ hadj j), sub_zero,
        mul_one]
    · rw [mul_zero]
      push Not at hadj
      obtain ⟨j, hj⟩ := hadj
      have h5 : (S).con (i, a) (j, x j) = 1 := by rw [hcon, ite_eq_left (hx ▸ hj)]
      refine prod_eq_zero (mem_univ j) ?_
      rw [h5, sub_self, mul_zero, ite_self]
    · refine prod_eq_zero (mem_univ i) (ite_eq_right fun h ↦ hx (h rfl))
  have h4 : (S).int (clear S) = ∑ i, ∑ a, μ i a * clear S (i, a) := Fintype.sum_prod_type _
  rw [h4]
  simp only [key]
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ by simp

end ClearRows
