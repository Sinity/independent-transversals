module

public import ConstantTen.Basic
public import ConstantTen.Weights

@[expose] public section

/-!
# Local steps

`D` is the set of unfinished rows and `X` the present transversal. A step gives a new label `u` to
a row of `D`: directly, or after a change in one row (`single`), in two rows whose labels both
block `u` (`fork`), or in two rows one after the other (`chain`). The total weight of all steps is
bounded from below for a fixed `X`.
-/

namespace ConstantTen

open Finset Function

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (D : Finset ι) (X : ι → κ)

/-- `y` may replace the only blocker of `u`. -/
def IsSingle (u y : ι × κ) : Prop :=
  y.1 ∉ D ∧ bl G X u = {y.1} ∧ bl G X y = ∅ ∧ ¬ G.Adj u y

/-- `y` and `z` may replace the two blockers of `u`. -/
def IsFork (u y z : ι × κ) : Prop :=
  y.1 ∉ D ∧ z.1 ∉ D ∧ y.1 ≠ z.1 ∧ bl G X u = {y.1, z.1} ∧ bl G X y = ∅ ∧ bl G X z = ∅ ∧
    ¬ G.Adj u y ∧ ¬ G.Adj u z ∧ ¬ G.Adj y z

/-- `z` may replace the only blocker of `y`, and then `y` the only blocker of `u`. -/
def IsChain (u y z : ι × κ) : Prop :=
  y.1 ∉ D ∧ z.1 ∉ D ∧ bl G X u = {y.1} ∧ bl G X y = {z.1} ∧ bl G X z = ∅ ∧
    ¬ G.Adj u y ∧ ¬ G.Adj u z ∧ ¬ G.Adj y z

instance (u y : ι × κ) : Decidable (IsSingle G D X u y) := by unfold IsSingle; infer_instance
instance (u y z : ι × κ) : Decidable (IsFork G D X u y z) := by unfold IsFork; infer_instance
instance (u y z : ι × κ) : Decidable (IsChain G D X u y z) := by unfold IsChain; infer_instance

noncomputable section

def direct (u : ι × κ) : ℝ := if bl G X u = ∅ then 1 else 0

def single (φ : ι × κ → ι → ℝ) (u : ι × κ) : ℝ :=
  ∑ y, if IsSingle G D X u y then φ u y.1 else 0

/-- The weight of a single, as a function of the label and the helper row. -/
def singleWeight (u : ι × κ) (j : ι) : ℝ := 1 / (2 * d - deg G u j)

/-- The weight of a fork. -/
def forkWeight (u : ι × κ) (j k : ι) : ℝ := 1 / (d * (2 * d - (deg G u j + deg G u k)))

def fork (u : ι × κ) : ℝ :=
  ∑ y, ∑ z, if IsFork G D X u y z then forkWeight G d u y.1 z.1 else 0

def chain (u : ι × κ) : ℝ := ∑ y, ∑ z, if IsChain G D X u y z then 1 / (d : ℝ) ^ 2 else 0

/-- The number of blocked labels of a finished row. -/
def lost (k : ι) : ℝ := if k ∈ D then 0 else ∑ c, if bl G X (k, c) = ∅ then 0 else 1

/-- Labels of a finished row that an unfinished row blocks, and superfluous blockers. -/
def waste (y : ι × κ) : ℝ :=
  (if bl G X y ⊆ Dᶜ then 0 else 1) + (#(bl G X y) - if bl G X y = ∅ then 0 else 1)

def charge (y : ι × κ) : ℝ := ∑ k ∈ bl G X y, lost G D X k

def rowWaste (j : ι) : ℝ := if j ∈ D then 0 else ∑ b, waste G D X (j, b)

def rowCharge (j : ι) : ℝ := if j ∈ D then 0 else ∑ b, charge G D X (j, b)

variable {G d D X} {F : Finset (ι → κ)} {u y : ι × κ} {j k : ι}

omit [DecidableEq κ] in
theorem lost_nonneg (k : ι) : 0 ≤ lost G D X k := by
  unfold lost; split_ifs <;> first | rfl | exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

omit [Fintype κ] [DecidableEq κ] in
theorem waste_nonneg (y : ι × κ) : 0 ≤ waste G D X y := by
  unfold waste
  have : (0 : ℝ) ≤ #(bl G X y) - if bl G X y = ∅ then 0 else 1 := by
    split_ifs with h
    · simp
    · have : 1 ≤ #(bl G X y) := card_pos.2 (ne_empty_iff_nonempty.1 h)
      have : (1 : ℝ) ≤ #(bl G X y) := by exact_mod_cast this
      linarith
  split_ifs at * <;> linarith

omit [DecidableEq κ] in
theorem charge_nonneg (y : ι × κ) : 0 ≤ charge G D X y := sum_nonneg fun _ _ ↦ lost_nonneg _

omit [DecidableEq κ] in
theorem rowWaste_nonneg (j : ι) : 0 ≤ rowWaste G D X j := by
  unfold rowWaste; split_ifs <;> first | rfl | exact sum_nonneg fun _ _ ↦ waste_nonneg _

omit [DecidableEq κ] in
theorem rowCharge_nonneg (j : ι) : 0 ≤ rowCharge G D X j := by
  unfold rowCharge; split_ifs <;> first | rfl | exact sum_nonneg fun _ _ ↦ charge_nonneg _

omit [DecidableEq ι] [DecidableEq κ] in
/-- One row of a sum over all labels. -/
theorem row_le {f : ι × κ → ℝ} (hf : ∀ y, 0 ≤ f y) (j : ι) : ∑ b, f (j, b) ≤ ∑ y, f y := by
  rw [Fintype.sum_prod_type]
  exact single_le_sum (f := fun i ↦ ∑ b, f (i, b)) (fun i _ ↦ sum_nonneg fun b _ ↦ hf _)
    (mem_univ j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem two_rows_le {f : ι × κ → ℝ} (hf : ∀ y, 0 ≤ f y) (hjk : j ≠ k) :
    ∑ b, f (j, b) + ∑ b, f (k, b) ≤ ∑ y, f y := by
  rw [Fintype.sum_prod_type]
  exact add_le_sum (f := fun i ↦ ∑ b, f (i, b)) (fun i _ ↦ sum_nonneg fun b _ ↦ hf _)
    (mem_univ j) (mem_univ k) hjk

omit [DecidableEq κ] in
theorem lost_eq (hk : k ∉ D) : lost G D X k = #{c | bl G X (k, c) ≠ ∅} := by
  simp only [lost, ite_eq_right hk, card_filter, Nat.cast_sum, ite_not, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_one]

namespace Closed

variable (h : Closed G d F)
include h

/-- Free labels of row `k` that are adjacent to neither `u` nor `y`. -/
theorem free_two (hk : k ∉ D) (u y : ι × κ) :
    (2 * d - lost G D X k - deg G u k - deg G y k : ℝ) ≤
      #{c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c) ∧ ¬ G.Adj y (k, c)} := by
  have h1 : (univ : Finset κ) ⊆
      ((({c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c) ∧ ¬ G.Adj y (k, c)} : Finset κ) ∪
        ({c | bl G X (k, c) ≠ ∅} : Finset κ)) ∪ ({c | G.Adj u (k, c)} : Finset κ)) ∪
        ({c | G.Adj y (k, c)} : Finset κ) := by
    intro c _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h2 := card_le_card h1
  rw [card_univ, h.size] at h2
  have h3 := h2.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [lost_eq hk]
  unfold deg
  have h4 : ((2 * d : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h3
  push_cast at h4 ⊢
  linarith

theorem free_one (hk : k ∉ D) (u : ι × κ) :
    (2 * d - lost G D X k - deg G u k : ℝ) ≤
      #{c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c)} := by
  -- a label of row `k` itself has no neighbour there
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a⟩⟩
  · have := h.size
    have := h.pos
    simp at *
    omega
  have h1 := h.free_two (X := X) hk u (k, a)
  have h2 : deg G (k, a) k = 0 := h.deg_self (k, a)
  rw [h2, Nat.cast_zero, sub_zero] at h1
  refine h1.trans (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_))
  simp only [mem_filter] at hc ⊢
  tauto

omit [DecidableEq κ] h in
theorem single_nonneg {φ : ι × κ → ι → ℝ} (hφ : ∀ u j, 0 ≤ φ u j) (u : ι × κ) :
    0 ≤ single G D X φ u := sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hφ _ _; rfl]

omit [DecidableEq κ] in
theorem singleWeight_nonneg (u : ι × κ) (j : ι) : 0 ≤ singleWeight G d u j := by
  have : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
  have := h.d_pos
  exact div_nonneg zero_le_one (by linarith)

omit [DecidableEq κ] in
theorem deg_add_le (u : ι × κ) (hjk : j ≠ k) : (deg G u j + deg G u k : ℝ) ≤ d := by
  have h1 : deg G u j + deg G u k ≤ d :=
    (add_le_sum (f := deg G u) (fun _ _ ↦ Nat.zero_le _) (mem_univ j) (mem_univ k) hjk).trans
      (h.sum_deg_le u)
  exact_mod_cast h1

omit [DecidableEq κ] in
theorem forkWeight_nonneg (u : ι × κ) (hjk : j ≠ k) : 0 ≤ forkWeight G d u j k := by
  have := h.deg_add_le u hjk
  have := h.d_pos
  exact div_nonneg zero_le_one (mul_nonneg this.le (by linarith))

omit [DecidableEq κ] in
theorem fork_term_nonneg (u y z : ι × κ) :
    0 ≤ if IsFork G D X u y z then forkWeight G d u y.1 z.1 else 0 := by
  split_ifs with hf
  · exact h.forkWeight_nonneg u hf.2.2.1
  · rfl

omit [DecidableEq κ] in
theorem fork_nonneg (u : ι × κ) : 0 ≤ fork G d D X u :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ h.fork_term_nonneg _ _ _

omit [DecidableEq κ] h in
theorem chain_nonneg (u : ι × κ) : 0 ≤ chain G d D X u :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem single_ge {φ : ι × κ → ι → ℝ} (hφ : ∀ u j, 0 ≤ φ u j) (hj : j ∉ D)
    (hu : bl G X u = {j}) :
    (2 * d - lost G D X j - deg G u j) * φ u j ≤ single G D X φ u := by
  refine le_trans ?_ (row_le (fun y ↦ by split_ifs <;> [exact hφ _ _; rfl]) j)
  refine (mul_le_mul_of_nonneg_right (h.free_one hj u) (hφ u j)).trans_eq ?_
  rw [card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  simp [IsSingle, hj, hu]

/-- Singles with the weight `singleWeight`. -/
theorem single_weight_ge (hj : j ∉ D) (hu : bl G X u = {j}) :
    1 - lost G D X j / d ≤ single G D X (singleWeight G d) u := by
  refine le_trans ?_ (h.single_ge h.singleWeight_nonneg hj hu)
  have h1 : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
  have h2 := h.d_pos
  have h3 := lost_nonneg (G := G) (D := D) (X := X) j
  have h4 : (0 : ℝ) < 2 * d - deg G u j := by linarith
  have h5 : lost G D X j / (2 * d - deg G u j) ≤ lost G D X j / d := by gcongr; linarith
  have h6 : (2 * d - lost G D X j - deg G u j) * singleWeight G d u j =
      1 - lost G D X j / (2 * d - deg G u j) := by
    unfold singleWeight
    field_simp
    ring
  linarith

/-- Singles with the weight `1 / d`. -/
theorem single_one_ge (hj : j ∉ D) (hu : bl G X u = {j}) :
    1 - lost G D X j / d ≤ single G D X (fun _ _ ↦ 1 / (d : ℝ)) u := by
  refine le_trans ?_ (h.single_ge (fun _ _ ↦ by positivity) hj hu)
  have h1 : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
  have h2 := h.d_pos
  rw [mul_one_div, one_sub_div h2.ne']
  exact div_le_div_of_nonneg_right (by linarith) h2.le

theorem fork_ge (hj : j ∉ D) (hk : k ∉ D) (hjk : j ≠ k) (hu : bl G X u = {j, k}) :
    1 - (lost G D X j + lost G D X k) / d ≤ fork G d D X u := by
  classical
  let f (y z : ι × κ) : ℝ := if IsFork G D X u y z then forkWeight G d u y.1 z.1 else 0
  have hf (y z) : 0 ≤ f y z := h.fork_term_nonneg u y z
  let A (i : ι) : Finset κ := {b | bl G X (i, b) = ∅ ∧ ¬ G.Adj u (i, b)}
  let p : ℝ := ∑ b ∈ A j, ∑ c ∈ A k, if G.Adj (j, b) (k, c) then 0 else 1
  let w := forkWeight G d u j k
  have e1 : ∑ b, ∑ c, f (j, b) (k, c) = p * w := by
    simp only [p, f, A, sum_mul, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : bl G X (j, b) = ∅ ∧ ¬ G.Adj u (j, b)
    · rw [ite_eq_left hb, sum_mul]
      refine sum_congr rfl fun c _ ↦ ?_
      simp only [IsFork, hj, hk, hu, hb.1, hb.2, w]
      split_ifs <;> simp_all
    · rw [ite_eq_right hb, zero_mul]
      refine sum_eq_zero fun c _ ↦ ite_eq_right ?_
      unfold IsFork
      tauto
  have e2 : ∑ c, ∑ b, f (k, c) (j, b) = p * w := by
    rw [← e1, sum_comm]
    refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
    have hw : forkWeight G d u k j = forkWeight G d u j k := by
      unfold forkWeight; rw [add_comm]
    have : IsFork G D X u (k, c) (j, b) ↔ IsFork G D X u (j, b) (k, c) := by
      simp only [IsFork, G.adj_comm (k, c) (j, b), pair_comm k j, ne_comm (a := k)]
      tauto
    simp only [f, this, hw]
  have low : p * w + p * w ≤ fork G d D X u := by
    refine le_trans ?_ (two_rows_le (f := fun y ↦ ∑ z, f y z)
      (fun y ↦ sum_nonneg fun z _ ↦ hf y z) hjk)
    calc
      _ = ∑ b, ∑ c, f (j, b) (k, c) + ∑ c, ∑ b, f (k, c) (j, b) := by rw [e1, e2]
      _ ≤ _ := add_le_add (sum_le_sum fun b _ ↦ row_le (hf _) k)
        (sum_le_sum fun c _ ↦ row_le (hf _) j)
  have sz (i) : (#(A i) : ℝ) ≤ 2 * d := by
    have : #(A i) ≤ 2 * d := h.size ▸ card_le_univ _
    exact_mod_cast this
  have bd1 : (#(A j) : ℝ) * (#(A k) - d) ≤ p := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun b _ ↦ ?_
    have h1 : (∑ c ∈ A k, if G.Adj (j, b) (k, c) then (1 : ℝ) else 0) ≤ d := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> norm_num).trans ?_
      rw [sum_boole]
      exact_mod_cast h.deg_le (j, b) k
    have h2 : (∑ c ∈ A k, if G.Adj (j, b) (k, c) then (1 : ℝ) else 0) +
        ∑ c ∈ A k, (if G.Adj (j, b) (k, c) then (0 : ℝ) else 1) = #(A k) := by
      rw [← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun c _ ↦ by split_ifs <;> norm_num
    linarith
  have bd2 : (#(A k) : ℝ) * (#(A j) - d) ≤ p := by
    simp only [p]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun c _ ↦ ?_
    have h1 : (∑ b ∈ A j, if G.Adj (j, b) (k, c) then (1 : ℝ) else 0) ≤ d := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> norm_num).trans ?_
      rw [sum_boole]
      have := h.deg_le (k, c) j
      simp only [deg, G.adj_comm (k, c)] at this
      exact_mod_cast this
    have h2 : (∑ b ∈ A j, if G.Adj (j, b) (k, c) then (1 : ℝ) else 0) +
        ∑ b ∈ A j, (if G.Adj (j, b) (k, c) then (0 : ℝ) else 1) = #(A j) := by
      rw [← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun c _ ↦ by split_ifs <;> norm_num
    linarith
  have hp : 0 ≤ p := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have a1 := h.free_one (X := X) hj u
  have a2 := h.free_one (X := X) hk u
  have main := pairs_ge (s := deg G u j + deg G u k) (b := lost G D X j + lost G D X k) h.d_pos
    (h.deg_add_le u hjk) (add_nonneg (lost_nonneg _) (lost_nonneg _))
    (sz j) (sz k) (by simp only [A]; linarith) hp bd1 bd2
  refine main.trans (le_trans (le_of_eq ?_) low)
  simp only [w, forkWeight]
  ring

/-- Singles with weight `1 / d` together with chains. -/
theorem chain_ge (hj : j ∉ D) (hu : bl G X u = {j}) :
    1 - rowWaste G D X j / d - rowCharge G D X j / d ^ 2 ≤
      single G D X (fun _ _ ↦ 1 / (d : ℝ)) u + chain G d D X u := by
  have hd := h.d_pos
  let C (y : ι × κ) : ℝ := ∑ z, if IsChain G D X u y z then 1 / (d : ℝ) ^ 2 else 0
  have hC (y) : 0 ≤ C y := sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  let f (y : ι × κ) : ℝ := (if IsSingle G D X u y then 1 / (d : ℝ) else 0) + C y
  have hf (y) : 0 ≤ f y := add_nonneg (by split_ifs <;> positivity) (hC y)
  let e (b : κ) : ℝ := ∑ k ∈ bl G X (j, b), (deg G u k : ℝ)
  have he (b) : 0 ≤ e b := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have point (b : κ) : (if G.Adj u (j, b) then 0 else 1 / (d : ℝ)) - waste G D X (j, b) / d -
      charge G D X (j, b) / d ^ 2 - e b / d ^ 2 ≤ f (j, b) := by
    have w0 : 0 ≤ waste G D X (j, b) / d := div_nonneg (waste_nonneg _) hd.le
    have c0 : 0 ≤ charge G D X (j, b) / d ^ 2 := div_nonneg (charge_nonneg _) (by positivity)
    have e0 : 0 ≤ e b / d ^ 2 := div_nonneg (he b) (by positivity)
    by_cases hub : G.Adj u (j, b)
    · rw [ite_eq_left hub]
      linarith [hf (j, b)]
    rw [ite_eq_right hub]
    have big (hw : 1 ≤ waste G D X (j, b)) : 1 / (d : ℝ) ≤ waste G D X (j, b) / d := by gcongr
    by_cases h0 : bl G X (j, b) = ∅
    · have : f (j, b) = 1 / d + C (j, b) := by simp [f, IsSingle, hj, hu, h0, hub]
      linarith [hC (j, b)]
    by_cases h1 : bl G X (j, b) ⊆ Dᶜ
    swap
    · have := big (by
        have : 1 ≤ #(bl G X (j, b)) := card_pos.2 (ne_empty_iff_nonempty.1 h0)
        have : (1 : ℝ) ≤ #(bl G X (j, b)) := by exact_mod_cast this
        simp only [waste, ite_eq_right h0, ite_eq_right h1]
        linarith)
      linarith [hf (j, b)]
    by_cases h2 : #(bl G X (j, b)) = 1
    swap
    · have := big (by
        have : 1 ≤ #(bl G X (j, b)) := card_pos.2 (ne_empty_iff_nonempty.1 h0)
        have : 2 ≤ #(bl G X (j, b)) := by omega
        have : (2 : ℝ) ≤ #(bl G X (j, b)) := by exact_mod_cast this
        simp only [waste, ite_eq_right h0, ite_eq_left h1]
        linarith)
      linarith [hf (j, b)]
    obtain ⟨k, hk⟩ := card_eq_one.1 h2
    have hkD : k ∉ D := by simpa [hk] using h1
    have h3 : (2 * d - lost G D X k - deg G u k - deg G (j, b) k) / (d : ℝ) ^ 2 ≤ C (j, b) := by
      refine le_trans ?_ (row_le (fun z ↦ by split_ifs <;> positivity) k)
      refine (div_le_div_of_nonneg_right (h.free_two (X := X) hkD u (j, b))
        (by positivity)).trans_eq ?_
      rw [card_filter, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun c _ ↦ ?_
      simp only [IsChain, hj, hkD, hu, hk, hub, not_false_eq_true, true_and]
      split_ifs <;> simp
    have h4 : (deg G (j, b) k : ℝ) ≤ d := by exact_mod_cast h.deg_le (j, b) k
    have h5 : (d - lost G D X k - deg G u k) / (d : ℝ) ^ 2 ≤ C (j, b) :=
      (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans h3
    have h6 : (d - lost G D X k - deg G u k) / (d : ℝ) ^ 2 =
        1 / d - lost G D X k / d ^ 2 - deg G u k / d ^ 2 := by
      field_simp
    have h7 : f (j, b) ≥ C (j, b) := le_add_of_nonneg_left (by split_ifs <;> positivity)
    simp only [charge, e, hk, sum_singleton] at *
    linarith
  have total : ∑ b, f (j, b) ≤ single G D X (fun _ _ ↦ 1 / (d : ℝ)) u + chain G d D X u := by
    refine (row_le hf j).trans_eq ?_
    simp only [f, sum_add_distrib]
    rfl
  refine le_trans ?_ ((sum_le_sum fun b _ ↦ point b).trans total)
  simp only [sum_sub_distrib, ← sum_div]
  have s1 : ∑ b, (if G.Adj u (j, b) then 0 else 1 / (d : ℝ)) = (2 * d - deg G u j) / d := by
    have : (∑ b : κ, if G.Adj u (j, b) then (1 : ℝ) else 0) = deg G u j := by
      rw [sum_boole]; rfl
    have h2 : (∑ _b : κ, (1 : ℝ)) = 2 * d := by simp [h.size]
    rw [← this, ← h2, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  have s2 : ∑ b, e b ≤ d * (d - deg G u j) := by
    have hdeg : (∑ k ∈ univ.erase j, (deg G u k : ℝ)) ≤ d - deg G u j := by
      rw [sum_erase_eq_sub (mem_univ j)]
      have : ((∑ k, deg G u k : ℕ) : ℝ) ≤ d := by exact_mod_cast h.sum_deg_le u
      push_cast at this
      linarith
    calc
      ∑ b, e b = ∑ b, ∑ k ∈ univ.erase j, if k ∈ bl G X (j, b) then (deg G u k : ℝ) else 0 := by
        refine sum_congr rfl fun b _ ↦ ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun hk ↦ ⟨fun e ↦ h.self_notMem X (j, b) (e ▸ hk), hk⟩, fun hk ↦ hk.2⟩
      _ = ∑ k ∈ univ.erase j, (#{b | k ∈ bl G X (j, b)} : ℝ) * deg G u k := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ univ.erase j, (d : ℝ) * deg G u k := by
        gcongr with k
        refine le_trans ?_ (h.blocked_le X k)
        exact card_le_card_of_injOn (fun b ↦ (j, b)) (fun b hb ↦ by simpa using hb)
          fun _ _ _ _ e ↦ (Prod.mk.inj e).2
      _ ≤ _ := by
        rw [← mul_sum]
        gcongr
  rw [s1]
  have r1 : rowWaste G D X j = ∑ b, waste G D X (j, b) := ite_eq_right hj
  have r2 : rowCharge G D X j = ∑ b, charge G D X (j, b) := ite_eq_right hj
  rw [r1, r2]
  have s3 : (∑ b, e b) / (d : ℝ) ^ 2 ≤ (d - deg G u j) / d := by
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith
  have s4 : (2 * d - deg G u j) / (d : ℝ) - (d - deg G u j) / d = 1 := by
    field_simp
    ring
  linarith

end Closed

end

end ConstantTen
