module

public import MoreTransversals.Back

@[expose] public section

/-!
# Two helpers, forwards

`D` is a set of rows and `X` a transversal of the closed family. The label `u` for a row of `D` is
blocked by the row `j` only, and `w = (j, c)` is not adjacent to `u`. We bound from below the total
weight of the steps that write `w`, keep the row of `u` and lead to a transversal that does not
block `u`. Helpers are rows outside `D`.
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (D : Finset ι) (X : ι → κ)

/-- The number of blockers. -/
def bad (u : ι × κ) : ℝ := #(bl G X u)

/-- Is there a blocker in `D`? -/
def hit (u : ι × κ) : ℝ := if Disjoint (bl G X u) D then 0 else 1

/-- The costs of the blockers. -/
def charge (L : ι → ℝ) (u : ι × κ) : ℝ := ∑ j ∈ bl G X u, L j

/-- The mass of a function on a row outside `D`. -/
def row (f : ι × κ → ℝ) (j : ι) : ℝ := if j ∈ D then 0 else ∑ c, f (j, c) / d

def L1 : ι → ℝ := row d D fun u ↦ if bl G X u = ∅ then 0 else 1

def L2 : ι → ℝ := row d D fun u ↦ bad G X u + hit G D X u + charge G X (L1 G d D X) u

def L3 : ι → ℝ := row d D fun u ↦ bad G X u + 2 * hit G D X u + charge G X (L2 G d D X) u

/-- The labels `y` with a single blocker, weighted by the neighbours of `u` in the row of this
blocker. The row `j` is excepted. -/
def side (u : ι × κ) (j : ι) (y : ι × κ) : ℝ :=
  ∑ m, if m ≠ j ∧ bl G X y = {m} then nb G d u m else 0

variable {G d D X} {F : Finset (ι → κ)} {j k l m : ι} {u v w : ι × κ}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem bad_nonneg (u : ι × κ) : 0 ≤ bad G X u := Nat.cast_nonneg _

omit [Fintype κ] [DecidableEq κ] in
theorem hit_nonneg (u : ι × κ) : 0 ≤ hit G D X u := by unfold hit; split_ifs <;> norm_num

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem charge_nonneg {L : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (u : ι × κ) : 0 ≤ charge G X L u :=
  sum_nonneg fun _ _ ↦ hL _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem charge_mono {L L' : ι → ℝ} (hL : ∀ j, L j ≤ L' j) (u : ι × κ) :
    charge G X L u ≤ charge G X L' u := sum_le_sum fun _ _ ↦ hL _

omit [Fintype ι] [DecidableEq κ] in
theorem row_nonneg {f : ι × κ → ℝ} (hf : ∀ u, 0 ≤ f u) (j : ι) : 0 ≤ row d D f j := by
  unfold row
  split_ifs
  · rfl
  · exact sum_nonneg fun c _ ↦ div_nonneg (hf _) (Nat.cast_nonneg _)

omit [Fintype ι] [DecidableEq κ] in
theorem row_mono {f g : ι × κ → ℝ} (hf : ∀ u, f u ≤ g u) (j : ι) : row d D f j ≤ row d D g j := by
  unfold row
  split_ifs
  · rfl
  · exact sum_le_sum fun c _ ↦ div_le_div_of_nonneg_right (hf _) (Nat.cast_nonneg _)

omit [DecidableEq κ] in
theorem L1_nonneg (j : ι) : 0 ≤ L1 G d D X j :=
  row_nonneg (fun _ ↦ by split_ifs <;> norm_num) j

omit [DecidableEq κ] in
theorem L2_nonneg (j : ι) : 0 ≤ L2 G d D X j :=
  row_nonneg (fun u ↦ add_nonneg (add_nonneg (bad_nonneg u) (hit_nonneg u))
    (charge_nonneg L1_nonneg u)) j

omit [DecidableEq κ] in
theorem L3_nonneg (j : ι) : 0 ≤ L3 G d D X j :=
  row_nonneg (fun u ↦ add_nonneg (add_nonneg (bad_nonneg u)
    (mul_nonneg zero_le_two (hit_nonneg u))) (charge_nonneg L2_nonneg u)) j

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem one_le_bad (h : bl G X u ≠ ∅) : 1 ≤ bad G X u := by
  have : 1 ≤ #(bl G X u) := card_pos.2 (ne_empty_iff_nonempty.1 h)
  unfold bad
  exact_mod_cast this

omit [DecidableEq κ] in
theorem L1_le_L2 (j : ι) : L1 G d D X j ≤ L2 G d D X j := by
  refine row_mono (fun u ↦ ?_) j
  have h1 := hit_nonneg (G := G) (D := D) (X := X) u
  have h2 := charge_nonneg (G := G) (X := X) (L1_nonneg (G := G) (d := d) (D := D) (X := X)) u
  split_ifs with h
  · linarith [bad_nonneg (G := G) (X := X) u]
  · linarith [one_le_bad h]

omit [DecidableEq κ] in
theorem L2_le_L3 (j : ι) : L2 G d D X j ≤ L3 G d D X j := by
  refine row_mono (fun u ↦ ?_) j
  have h1 := hit_nonneg (G := G) (D := D) (X := X) u
  have h2 := charge_mono (G := G) (X := X) (L1_le_L2 (G := G) (d := d) (D := D) (X := X)) u
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem hit_eq_zero (h : Disjoint (bl G X u) D) : hit G D X u = 0 := by simp [hit, h]

omit [Fintype κ] [DecidableEq κ] in
theorem hit_eq_one (h : ¬ Disjoint (bl G X u) D) : hit G D X u = 1 := by simp [hit, h]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem ne_empty_of_hit (h : ¬ Disjoint (bl G X u) D) : bl G X u ≠ ∅ := by
  rintro e; exact h (by simp [e])

omit [DecidableEq κ] in
theorem side_nonneg (u : ι × κ) (j : ι) (y : ι × κ) : 0 ≤ side G d X u j y :=
  sum_nonneg fun m _ ↦ by split_ifs <;> [exact nb_nonneg _ _; rfl]

omit [DecidableEq κ] in
theorem side_eq {y : ι × κ} (hm : m ≠ j) (hy : bl G X y = {m}) :
    side G d X u j y = nb G d u m := by
  unfold side
  rw [sum_eq_single m]
  · simp [hm, hy]
  · intro m' _ hm'
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    rw [hy, singleton_inj] at h
    exact hm' h.symm
  · simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- Costs of the blockers of the labels of a row. -/
theorem sum_blockers (f : ι → ℝ) (j : ι) :
    ∑ c, (∑ l ∈ bl G X (j, c), f l) / d = ∑ l, f l * nb G d (l, X l) j := by
  simp only [bl, sum_filter, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_comm, ← sum_adj]
  exact sum_congr rfl fun c _ ↦ by
    simp only [G.adj_comm (l, X l)]
    split_ifs <;> simp

/-- A lower bound for a sum from an injective map into its range. -/
theorem sum_ge_of_inj' {α β : Type*} {S : Finset β} {f : β → ℝ} (hf : ∀ Y ∈ S, 0 ≤ f Y)
    (T : Finset α) (e : α → β) {x : α → ℝ} (hi : ∀ a ∈ T, ∀ b ∈ T, e a = e b → a = b)
    (h : ∀ a ∈ T, e a ∈ S ∧ x a ≤ f (e a)) : ∑ a ∈ T, x a ≤ ∑ Y ∈ S, f Y := by
  classical
  calc
    _ ≤ ∑ a ∈ T, f (e a) := sum_le_sum fun a ha ↦ (h a ha).2
    _ = ∑ Y ∈ T.image e, f Y := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun a ha ↦ (h a ha).1)
      fun Y hY _ ↦ hf Y hY

/-- The same for a constant. -/
theorem sum_ge_of_inj {α β : Type*} {S : Finset β} {f : β → ℝ} (hf : ∀ Y ∈ S, 0 ≤ f Y)
    (T : Finset α) (e : α → β) {x : ℝ} (hi : ∀ a ∈ T, ∀ b ∈ T, e a = e b → a = b)
    (h : ∀ a ∈ T, e a ∈ S ∧ x ≤ f (e a)) : #T * x ≤ ∑ Y ∈ S, f Y := by
  simpa using sum_ge_of_inj' (x := fun _ ↦ x) hf T e hi h

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableRel G.Adj] in
/-- After writing `(j, c)`. -/
theorem unblocked_update {Y : ι → κ} {c : κ} (h1 : ¬ G.Adj v (j, c))
    (h2 : ∀ k, k ≠ j → ¬ G.Adj v (k, Y k)) (k : ι) : ¬ G.Adj v (k, update Y j c k) := by
  by_cases e : k = j
  · subst e; simpa using h1
  · rw [update_of_ne e]; exact h2 k e

section

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
theorem put {Y : ι → κ} (hY : Y ∈ F) {c : κ} (hv : ∀ k, ¬ G.Adj (j, c) (k, Y k)) :
    update Y j c ∈ F := h.move Y hY (j, c) (bl_eq_empty.2 hv)

omit [DecidableEq κ] in
theorem nb_self (u : ι × κ) : nb G d u u.1 = 0 := by simp [nb, h.deg_self u]

omit [DecidableEq κ] in
/-- The mass of the free labels of row `k` that are adjacent to none of three labels. -/
theorem free_three (hk : k ∉ D) (u v w : ι × κ) :
    2 - L1 G d D X k - nb G d u k - nb G d v k - nb G d w k ≤
      (#{c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c) ∧ ¬ G.Adj v (k, c) ∧ ¬ G.Adj w (k, c)} : ℝ) /
        d := by
  classical
  have hd := h.d_pos
  have h1 : (univ : Finset κ) ⊆
      (((({c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c) ∧ ¬ G.Adj v (k, c) ∧ ¬ G.Adj w (k, c)} :
        Finset κ) ∪ ({c | bl G X (k, c) ≠ ∅} : Finset κ)) ∪ ({c | G.Adj u (k, c)} : Finset κ)) ∪
        ({c | G.Adj v (k, c)} : Finset κ)) ∪ ({c | G.Adj w (k, c)} : Finset κ) := by
    intro c _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h2 := card_le_card h1
  rw [card_univ, h.size] at h2
  have h3 := h2.trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le _ _) _)) _)) _))
  have h4 : ((2 * d : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h3
  have h5 : L1 G d D X k = (#{c | bl G X (k, c) ≠ ∅} : ℝ) / d := by
    rw [L1, row, ite_eq_right hk, ← sum_div, card_filter, Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun c _ ↦ by by_cases e : bl G X (k, c) = ∅ <;> simp [e]
  rw [h5, nb, nb, nb, le_div_iff₀ hd]
  have h6 : (2 - (#{c | bl G X (k, c) ≠ ∅} : ℝ) / d - deg G u k / d - deg G v k / d -
      deg G w k / d) * d = 2 * d - #{c | bl G X (k, c) ≠ ∅} - deg G u k - deg G v k -
        deg G w k := by field_simp
  rw [h6]
  unfold deg
  push_cast at h4
  linarith

omit [DecidableEq κ] in
theorem free_two' (hk : k ∉ D) (u v : ι × κ) :
    2 - L1 G d D X k - nb G d u k - nb G d v k ≤
      (#{c | bl G X (k, c) = ∅ ∧ ¬ G.Adj u (k, c) ∧ ¬ G.Adj v (k, c)} : ℝ) / d := by
  have h0 := h.d_pos
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a⟩⟩
  · have := h.size
    have := h.pos
    simp at *
    omega
  have h1 := free_three (X := X) h hk u v (k, a)
  have h2 : nb G d (k, a) k = 0 := nb_self h (k, a)
  rw [h2, sub_zero] at h1
  refine h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_)) h0.le)
  simp only [mem_filter] at hc ⊢
  tauto

omit [DecidableEq κ] in
/-- The mass of the labels of row `k` that are adjacent to neither of two labels. -/
theorem clear_two (u v : ι × κ) (k : ι) :
    2 - nb G d u k - nb G d v k ≤ (#{c | ¬ G.Adj u (k, c) ∧ ¬ G.Adj v (k, c)} : ℝ) / d := by
  classical
  have hd := h.d_pos
  have h1 : (univ : Finset κ) ⊆ (({c | ¬ G.Adj u (k, c) ∧ ¬ G.Adj v (k, c)} : Finset κ) ∪
      ({c | G.Adj u (k, c)} : Finset κ)) ∪ ({c | G.Adj v (k, c)} : Finset κ) := by
    intro c _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h2 := card_le_card h1
  rw [card_univ, h.size] at h2
  have h3 := h2.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h4 : ((2 * d : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h3
  rw [nb, nb, le_div_iff₀ hd]
  have h6 : (2 - (deg G u k : ℝ) / d - deg G v k / d) * d = 2 * d - deg G u k - deg G v k := by
    field_simp
  rw [h6]
  unfold deg
  push_cast at h4
  linarith

omit [DecidableEq κ] in
/-- Pairs of labels of two rows without an edge. -/
theorem pairs_ge (S T : Finset κ) (l m : ι) :
    (#S : ℝ) / d * (#T / d - 1) ≤
      (#{p ∈ S ×ˢ T | ¬ G.Adj (l, p.1) (m, p.2)} : ℝ) / d ^ 2 := by
  classical
  have hd := h.d_pos
  have h1 (b : κ) : (#T : ℝ) - d ≤ #{e ∈ T | ¬ G.Adj (l, b) (m, e)} := by
    have e1 := card_filter_add_card_filter_not (s := T) (fun e ↦ G.Adj (l, b) (m, e))
    have e2 : #{e ∈ T | G.Adj (l, b) (m, e)} ≤ d :=
      (card_le_card (filter_subset_filter _ (subset_univ T))).trans (h.deg_le (l, b) m)
    have e3 : (#T : ℝ) = #{e ∈ T | G.Adj (l, b) (m, e)} + #{e ∈ T | ¬ G.Adj (l, b) (m, e)} := by
      exact_mod_cast e1.symm
    have e4 : (#{e ∈ T | G.Adj (l, b) (m, e)} : ℝ) ≤ d := by exact_mod_cast e2
    linarith
  have h2 : (#{p ∈ S ×ˢ T | ¬ G.Adj (l, p.1) (m, p.2)} : ℝ) =
      ∑ b ∈ S, (#{e ∈ T | ¬ G.Adj (l, b) (m, e)} : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [sum_product]
  rw [h2, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ b ∈ S, ((#T : ℝ) - d) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum fun b _ ↦ h1 b

end

/-! ### The weight of single steps -/

section

variable (h : Closed G d F) {Y : ι → κ}
include h

theorem two_ge_zero (hs : Same {j} X Y) : 3 ≤ two G d j X Y := by
  have hd := h.d_pos
  have h1 : 0 ≤ ∑ l, (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj (j, Y j) (l, X l) then
      2 / (2 - nb G d (j, Y j) l) / d else 0) := sum_nonneg fun l _ ↦ by
    split_ifs
    · exact div_nonneg (div_nonneg zero_le_two (by linarith [nb_le_one h (j, Y j) l])) hd.le
    · rfl
  have h2 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] :
      0 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) :=
    sum_nonneg fun l _ ↦ sum_nonneg fun m _ ↦ by split_ifs <;> positivity
  unfold two
  rw [ite_eq_left hs]
  linarith [h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (l, Y l) (m, X m)), h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧
      G.Adj (j, Y j) (l, X l) ∧ G.Adj (j, Y j) (m, X m))]

theorem two_ge_one (hl : l ≠ j) (hs : Same {j, l} X Y) (ha : G.Adj (j, Y j) (l, X l)) :
    2 / (2 - nb G d (j, Y j) l) / d ≤ two G d j X Y := by
  have hd := h.d_pos
  have h1 := single_le_sum (f := fun l ↦ (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj (j, Y j) (l, X l) then
      2 / (2 - nb G d (j, Y j) l) / d else 0)) (fun l _ ↦ by
    split_ifs
    · exact div_nonneg (div_nonneg zero_le_two (by linarith [nb_le_one h (j, Y j) l])) hd.le
    · rfl) (mem_univ l)
  rw [ite_eq_left ⟨hl, hs, ha⟩] at h1
  have h2 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] :
      0 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) :=
    sum_nonneg fun l _ ↦ sum_nonneg fun m _ ↦ by split_ifs <;> positivity
  have h3 : (0 : ℝ) ≤ if Same {j} X Y then 3 else 0 := by split_ifs <;> norm_num
  unfold two
  linarith [h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (l, Y l) (m, X m)), h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧
      G.Adj (j, Y j) (l, X l) ∧ G.Adj (j, Y j) (m, X m))]

theorem two_ge_chain (hl : l ≠ j) (hm : m ≠ j) (hlm : l ≠ m) (hs : Same {j, l, m} X Y)
    (ha : G.Adj (j, Y j) (l, X l)) (hb : G.Adj (l, Y l) (m, X m)) :
    1 / (d : ℝ) ^ 2 ≤ two G d j X Y := by
  have hd := h.d_pos
  have h0 : 0 ≤ ∑ l, (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj (j, Y j) (l, X l) then
      2 / (2 - nb G d (j, Y j) l) / d else 0) := sum_nonneg fun l _ ↦ by
    split_ifs
    · exact div_nonneg (div_nonneg zero_le_two (by linarith [nb_le_one h (j, Y j) l])) hd.le
    · rfl
  have h1 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] (l) :
      0 ≤ ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) :=
    sum_nonneg fun m _ ↦ by split_ifs <;> positivity
  have h2 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] :
      0 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) := sum_nonneg fun l _ ↦ h1 p l
  have h4 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] (hp : p l m) :
      1 / (d : ℝ) ^ 2 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) := by
    refine le_trans ?_ (single_le_sum (fun l _ ↦ h1 p l) (mem_univ l))
    refine le_trans ?_ (single_le_sum (fun m _ ↦ by split_ifs <;> positivity) (mem_univ m))
    rw [ite_eq_left hp]
  have h3 : (0 : ℝ) ≤ if Same {j} X Y then 3 else 0 := by split_ifs <;> norm_num
  unfold two
  linarith [h4 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (l, Y l) (m, X m)) ⟨⟨hl, hm, hlm, hs⟩, ha, hb⟩,
    h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧
      G.Adj (j, Y j) (l, X l) ∧ G.Adj (j, Y j) (m, X m))]

theorem two_ge_fork (hl : l ≠ j) (hm : m ≠ j) (hlm : l ≠ m) (hs : Same {j, l, m} X Y)
    (ha : G.Adj (j, Y j) (l, X l)) (hb : G.Adj (j, Y j) (m, X m)) :
    2 / (d : ℝ) ^ 2 ≤ two G d j X Y := by
  have hd := h.d_pos
  have h0 : 0 ≤ ∑ l, (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj (j, Y j) (l, X l) then
      2 / (2 - nb G d (j, Y j) l) / d else 0) := sum_nonneg fun l _ ↦ by
    split_ifs
    · exact div_nonneg (div_nonneg zero_le_two (by linarith [nb_le_one h (j, Y j) l])) hd.le
    · rfl
  have h1 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] (l) :
      0 ≤ ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) :=
    sum_nonneg fun m _ ↦ by split_ifs <;> positivity
  have h2 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] :
      0 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) := sum_nonneg fun l _ ↦ h1 p l
  have h5 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] (l m) (hp : p l m) :
      1 / (d : ℝ) ^ 2 ≤ ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) := by
    refine le_trans ?_ (single_le_sum (fun m _ ↦ by split_ifs <;> positivity) (mem_univ m))
    rw [ite_eq_left hp]
  have h4 (p : ι → ι → Prop) [∀ l m, Decidable (p l m)] (hp : p l m) (hp' : p m l) :
      2 / (d : ℝ) ^ 2 ≤ ∑ l, ∑ m, (if p l m then 1 / (d : ℝ) ^ 2 else 0) := by
    refine le_trans ?_ (add_le_sum (fun l _ ↦ h1 p l) (mem_univ l) (mem_univ m) hlm)
    have := h5 p l m hp
    have := h5 p m l hp'
    have e : 2 / (d : ℝ) ^ 2 = 1 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 := by ring
    linarith
  have h3 : (0 : ℝ) ≤ if Same {j} X Y then 3 else 0 := by split_ifs <;> norm_num
  have hs' : Same {j, m, l} X Y := by rwa [pair_comm m l]
  unfold two
  linarith [h4 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (j, Y j) (m, X m)) ⟨⟨hl, hm, hlm, hs⟩, ha, hb⟩ ⟨⟨hm, hl, hlm.symm, hs'⟩, hb, ha⟩,
    h2 (fun l m ↦ (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧
      G.Adj (j, Y j) (l, X l) ∧ G.Adj (l, Y l) (m, X m))]

end

/-- `Y` agrees with `X` in the rows of `D`, except possibly in the row `i`. -/
def Kept (D : Finset ι) (X : ι → κ) (i : ι) (Y : ι → κ) : Prop := ∀ k ∈ D, k ≠ i → Y k = X k

instance (D : Finset ι) (X : ι → κ) (i : ι) (Y : ι → κ) : Decidable (Kept D X i Y) :=
  inferInstanceAs (Decidable (∀ k ∈ D, k ≠ i → Y k = X k))

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem Kept.put {Y : ι → κ} {i : ι} (hY : Kept D X i Y) (hj : j ∉ D) (c : κ) :
    Kept D X i (update Y j c) := fun k hk hki ↦ by
  rw [update_of_ne (ne_of_mem_of_not_mem hk hj)]
  exact hY k hk hki

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem Kept.root {Y : ι → κ} {i : ι} (hY : Kept D X i Y) (a : κ) :
    Kept D X i (update Y i a) := fun k hk hki ↦ by
  rw [update_of_ne hki]
  exact hY k hk hki

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Kept.refl (i : ι) : Kept D X i X := fun _ _ _ ↦ rfl

/-- The transversals to which the steps of this file lead. -/
def goal (F : Finset (ι → κ)) (D : Finset ι) (X : ι → κ) (u : ι × κ) (j : ι) (c : κ) :
    Finset (ι → κ) :=
  {Y ∈ F | Y j = c ∧ Y u.1 = X u.1 ∧ Kept D X u.1 Y ∧ ∀ k, ¬ G.Adj u (k, Y k)}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem not_adj_of_bl {S : Finset ι} (hu : bl G X u ⊆ S) (hk : k ∉ S) : ¬ G.Adj u (k, X k) :=
  fun e ↦ hk (hu (mem_bl.2 e))

/-- The steps with the label `(l, b)` in the row of the only blocker of `(j, c)`. -/
theorem steps_at (h : Closed G d F) (hX : X ∈ F) (hi : u.1 ∈ D) (hj : j ∉ D)
    (hu : bl G X u = {j}) {c : κ} (huc : ¬ G.Adj u (j, c)) (hl : l ∉ D)
    (hw : bl G X (j, c) = {l}) {b : κ} (hub : ¬ G.Adj u (l, b)) (hwb : ¬ G.Adj (j, c) (l, b)) :
    (2 / (2 - nb G d (j, c) l) - (bad G X (l, b) + hit G D X (l, b) +
      charge G X (L1 G d D X) (l, b)) - side G d X u j (l, b)) / d ≤
        ∑ Y ∈ goal (G := G) F D X u j c with Y l = b, two G d j X Y := by
  have hd := h.d_pos
  have hlj : l ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw, e]; exact mem_singleton_self j)
  have hui : u.1 ≠ j := fun e ↦ hj (e ▸ hi)
  have hli : u.1 ≠ l := fun e ↦ hl (e ▸ hi)
  have hnn : 0 ≤ ∑ Y ∈ goal (G := G) F D X u j c with Y l = b, two G d j X Y :=
    sum_nonneg fun Y _ ↦ two_nonneg h j X Y
  have hg1 := bad_nonneg (G := G) (X := X) (l, b)
  have hg2 := hit_nonneg (G := G) (D := D) (X := X) (l, b)
  have hg3 := charge_nonneg (G := G) (X := X) (L1_nonneg (G := G) (d := d) (D := D) (X := X)) (l, b)
  have hg4 := side_nonneg (G := G) (d := d) (X := X) u j (l, b)
  have ht0 := nb_nonneg (G := G) (d := d) (j, c) l
  have ht1 := nb_le_one h (j, c) l
  set t := nb G d (j, c) l
  have hω : 2 / (2 - t) ≤ 1 + t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- it is enough to have a large cost, or one step with the weight `2 / (2 - t)`
  have big (hg : 2 ≤ bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) :
      (2 / (2 - t) - (bad G X (l, b) + hit G D X (l, b) +
        charge G X (L1 G d D X) (l, b)) - side G d X u j (l, b)) / d ≤
          ∑ Y ∈ goal (G := G) F D X u j c with Y l = b, two G d j X Y :=
    le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) hnn
  have one (hY : update (update X l b) j c ∈ F) :
      (2 / (2 - t) - (bad G X (l, b) + hit G D X (l, b) +
        charge G X (L1 G d D X) (l, b)) - side G d X u j (l, b)) / d ≤
          ∑ Y ∈ goal (G := G) F D X u j c with Y l = b, two G d j X Y := by
    have hj' : update (update X l b) j c j = c := by simp
    have h1 := two_ge_one (X := X) (Y := update (update X l b) j c) h hlj (fun k hk ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [update_of_ne hk.1, update_of_ne hk.2]) (by
        rw [hj']; exact mem_bl.1 (hw ▸ mem_singleton_self l))
    rw [hj'] at h1
    refine le_trans (div_le_div_of_nonneg_right (by linarith) hd.le) (h1.trans ?_)
    refine single_le_sum (f := fun Y ↦ two G d j X Y) (fun Y _ ↦ two_nonneg h j X Y) ?_
    simp only [goal, mem_filter]
    refine ⟨⟨hY, by simp, by simp [hui, hli], ((Kept.refl _).put hl b).put hj c, ?_⟩,
      by simp [hlj]⟩
    refine unblocked_update huc fun k hk ↦ ?_
    by_cases e : k = l
    · subst e; simpa using hub
    · rw [update_of_ne e]
      exact not_adj_of_bl hu.subset (by simpa using hk)
  have wfree {Z : ι → κ} (hZ : ∀ k, k ≠ l → k ≠ j → ¬ G.Adj (j, c) (k, Z k)) (k : ι) :
      ¬ G.Adj (j, c) (k, update Z l b k) := by
    refine unblocked_update hwb (fun k hk ↦ ?_) k
    by_cases e : k = j
    · exact fun a ↦ h.rows _ _ a (by simp [e])
    · exact hZ k hk e
  have wX (k) (hk : k ≠ l) : ¬ G.Adj (j, c) (k, X k) :=
    not_adj_of_bl hw.subset (by simpa using hk)
  by_cases hy : bl G X (l, b) = ∅
  · exact one (put h (put h hX (bl_eq_empty.1 hy)) (wfree fun k hk _ ↦ wX k hk))
  have hb1 := one_le_bad hy
  by_cases hyD : Disjoint (bl G X (l, b)) D
  swap
  · exact big (by rw [hit_eq_one hyD]; linarith)
  by_cases hc : #(bl G X (l, b)) = 1
  swap
  · have : 2 ≤ #(bl G X (l, b)) := by
      have := card_pos.2 (ne_empty_iff_nonempty.1 hy)
      omega
    have : (2 : ℝ) ≤ bad G X (l, b) := by unfold bad; exact_mod_cast this
    exact big (by linarith)
  obtain ⟨m, hm⟩ := card_eq_one.1 hc
  have hmD : m ∉ D := by
    rw [hm, disjoint_singleton_left] at hyD
    exact hyD
  have hml : m ≠ l := fun e ↦ h.self_notMem X (l, b) (by rw [hm, e]; exact mem_singleton_self l)
  have hcm : charge G X (L1 G d D X) (l, b) = L1 G d D X m := by simp [charge, hm]
  have yX (k) (hk : k ≠ m) : ¬ G.Adj (l, b) (k, X k) :=
    not_adj_of_bl hm.subset (by simpa using hk)
  by_cases hmj : m = j
  · -- a temporary label in the row `j`
    subst hmj
    by_cases hL : 1 ≤ L1 G d D X m
    · exact big (by rw [hcm]; linarith)
    have h1 := free_two' (X := X) h hmD (l, b) (m, c)
    rw [show nb G d (m, c) m = 0 from nb_self h (m, c)] at h1
    have h2 := nb_le_one h (l, b) m
    have h3 : 0 < (#{e | bl G X (m, e) = ∅ ∧ ¬ G.Adj (l, b) (m, e) ∧ ¬ G.Adj (m, c) (m, e)} : ℝ) /
        d := by linarith [not_le.1 hL]
    have h4 : 0 < #{e | bl G X (m, e) = ∅ ∧ ¬ G.Adj (l, b) (m, e) ∧ ¬ G.Adj (m, c) (m, e)} := by
      by_contra h5
      rw [not_lt.1 h5 |> Nat.le_zero.1] at h3
      simp at h3
    obtain ⟨e, he⟩ := card_pos.1 h4
    simp only [mem_filter, mem_univ, true_and] at he
    have h5 := put h (put h hX (bl_eq_empty.1 he.1)) (j := l) (c := b)
      (unblocked_update he.2.1 fun k hk ↦ yX k hk)
    have h6 := put h h5 (j := m) (c := c) (wfree fun k hk hk' ↦ by
      rw [update_of_ne hk']; exact wX k hk)
    refine one ?_
    convert h6 using 1
    rw [update_comm hlj.symm, update_idem]
  -- a chain
  have hside : side G d X u j (l, b) = nb G d u m := side_eq hmj hm
  have h1 := free_three (X := X) h hmD u (j, c) (l, b)
  have h2 := nb_add_le h (j, c) hml
  have h3 := nb_le_one h (l, b) m
  have hmi : u.1 ≠ m := fun e ↦ hmD (e ▸ hi)
  refine le_trans (?_ : _ ≤ (#{e | bl G X (m, e) = ∅ ∧ ¬ G.Adj u (m, e) ∧ ¬ G.Adj (j, c) (m, e) ∧
    ¬ G.Adj (l, b) (m, e)} : ℝ) * (1 / (d : ℝ) ^ 2)) ?_
  · rw [show ∀ a : ℝ, a * (1 / (d : ℝ) ^ 2) = a / d / d by intro a; ring]
    refine div_le_div_of_nonneg_right ?_ hd.le
    rw [hcm, hside]
    linarith
  refine sum_ge_of_inj (fun Y _ ↦ two_nonneg h j X Y) _
    (fun e ↦ update (update (update X m e) l b) j c) (fun e _ e' _ he ↦ ?_) fun e he ↦ ?_
  · have := congrFun he m
    simpa [hmj, hml] using this
  simp only [mem_filter, mem_univ, true_and] at he
  obtain ⟨he, hue, hwe, hye⟩ := he
  have hY := put h (put h (put h hX (bl_eq_empty.1 he)) (j := l) (c := b)
    (unblocked_update hye yX)) (j := j) (c := c) (wfree fun k hk _ ↦ by
      by_cases e1 : k = m
      · subst e1; simpa using hwe
      · rw [update_of_ne e1]; exact wX k hk)
  refine ⟨?_, ?_⟩
  · simp only [goal, mem_filter]
    refine ⟨⟨hY, by simp, by simp [hui, hli, hmi],
      (((Kept.refl _).put hmD e).put hl b).put hj c, ?_⟩, by simp [hlj]⟩
    refine unblocked_update huc fun k hk ↦ ?_
    by_cases e1 : k = l
    · subst e1; simpa using hub
    rw [update_of_ne e1]
    by_cases e2 : k = m
    · subst e2; simpa using hue
    rw [update_of_ne e2]
    exact not_adj_of_bl hu.subset (by simpa using hk)
  · refine two_ge_chain h hlj hmj hml.symm (fun k hk ↦ ?_) ?_ ?_
    · simp only [mem_insert, mem_singleton, not_or] at hk
      rw [update_of_ne hk.1, update_of_ne hk.2.1, update_of_ne hk.2.2]
    · simpa using mem_bl.1 (hw ▸ mem_singleton_self l)
    · simpa [hlj] using mem_bl.1 (hm ▸ mem_singleton_self m)

/-- Two sets of free labels: twice the mass of the pairs without an edge. -/
theorem pair_mass {x y p q : ℝ} (hx : x ≤ 2) (hy : y ≤ 2) (hq : 0 ≤ q) (h : p ≤ x + y - 2)
    (h1 : x * (y - 1) ≤ q) (h2 : y * (x - 1) ≤ q) : p ≤ 2 * q := by
  rcases le_or_gt p 0 with hp | hp
  · linarith
  rcases le_total x y with hxy | hxy <;> nlinarith

/-- **Two helpers, forwards.** -/
theorem two_forward (h : Closed G d F) (hX : X ∈ F) (hi : u.1 ∈ D) (hj : j ∉ D)
    (hu : bl G X u = {j}) {c : κ} (huc : ¬ G.Adj u (j, c)) :
    3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c), (L2 G d D X l +
      2 * nb G d u l + ∑ b, side G d X u j (l, b) / d) ≤
        ∑ Y ∈ goal (G := G) F D X u j c, two G d j X Y := by
  have hd := h.d_pos
  have hui : u.1 ≠ j := fun e ↦ hj (e ▸ hi)
  have hnn : 0 ≤ ∑ Y ∈ goal (G := G) F D X u j c, two G d j X Y :=
    sum_nonneg fun Y _ ↦ two_nonneg h j X Y
  have hS (l) : 0 ≤ L2 G d D X l + 2 * nb G d u l + ∑ b, side G d X u j (l, b) / d :=
    add_nonneg (add_nonneg (L2_nonneg l) (mul_nonneg zero_le_two (nb_nonneg _ _)))
      (sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le)
  have hS' := sum_nonneg fun l (_ : l ∈ bl G X (j, c)) ↦ hS l
  have hg1 := bad_nonneg (G := G) (X := X) (j, c)
  have hg2 := hit_nonneg (G := G) (D := D) (X := X) (j, c)
  have uX (k) (hk : k ≠ j) : ¬ G.Adj u (k, X k) := not_adj_of_bl hu.subset (by simpa using hk)
  by_cases hw : bl G X (j, c) = ∅
  · have h1 := two_ge_zero (X := X) (Y := update X j c) (j := j) h fun k hk ↦
      update_of_ne (by simpa using hk) _ _
    refine le_trans (by linarith) (h1.trans (single_le_sum (f := fun Y ↦ two G d j X Y)
      (fun Y _ ↦ two_nonneg h j X Y) ?_))
    simp only [goal, mem_filter]
    exact ⟨put h hX (bl_eq_empty.1 hw), by simp, by simp [hui], (Kept.refl _).put hj c,
      unblocked_update huc uX⟩
  have hb1 := one_le_bad hw
  by_cases hwD : Disjoint (bl G X (j, c)) D
  swap
  · rw [hit_eq_one hwD]
    linarith
  have wX (k) (hk : k ∉ bl G X (j, c)) : ¬ G.Adj (j, c) (k, X k) := fun e ↦ hk (mem_bl.2 e)
  have hcard := card_pos.2 (ne_empty_iff_nonempty.1 hw)
  rcases (by omega : #(bl G X (j, c)) = 1 ∨ #(bl G X (j, c)) = 2 ∨ 3 ≤ #(bl G X (j, c))) with
    hc | hc | hc
  · -- one blocker
    obtain ⟨l, hl⟩ := card_eq_one.1 hc
    have hlD : l ∉ D := by
      rw [hl, disjoint_singleton_left] at hwD
      exact hwD
    have hbad : bad G X (j, c) = 1 := by simp [bad, hc]
    rw [hbad, hl, sum_singleton]
    set t := nb G d (j, c) l with ht
    have ht0 : 0 ≤ t := nb_nonneg _ _
    have ht1 : t ≤ 1 := nb_le_one h _ _
    have ha0 := nb_nonneg (G := G) (d := d) u l
    let B : Finset κ := {b | ¬ G.Adj u (l, b) ∧ ¬ G.Adj (j, c) (l, b)}
    let g : κ → ℝ := fun b ↦ bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)
    have hg (b) : 0 ≤ g b := add_nonneg (add_nonneg (bad_nonneg _) (hit_nonneg _))
      (charge_nonneg L1_nonneg _)
    have hB : 2 - nb G d u l - t ≤ (#B : ℝ) / d := clear_two h u (j, c) l
    have h1 : ∑ b ∈ B, (2 / (2 - t) - g b - side G d X u j (l, b)) / d ≤
        ∑ Y ∈ goal (G := G) F D X u j c, two G d j X Y := by
      rw [← sum_fiberwise (goal (G := G) F D X u j c) fun Y ↦ Y l]
      refine le_trans (sum_le_sum fun b hb ↦ ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        fun b _ _ ↦ sum_nonneg fun Y _ ↦ two_nonneg h j X Y)
      simp only [B, mem_filter, mem_univ, true_and] at hb
      exact steps_at h hX hi hj hu huc hlD hl hb.1 hb.2
    refine le_trans ?_ h1
    have h2 : ∑ b ∈ B, (2 / (2 - t) - g b - side G d X u j (l, b)) / d =
        (#B : ℝ) / d * (2 / (2 - t)) - (∑ b ∈ B, g b / d + ∑ b ∈ B, side G d X u j (l, b) / d) := by
      simp only [sub_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    have h3 : ∑ b ∈ B, g b / d ≤ L2 G d D X l := by
      rw [L2, row, ite_eq_right hlD]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun b _ _ ↦ div_nonneg (hg b) hd.le
    have h4 : ∑ b ∈ B, side G d X u j (l, b) / d ≤ ∑ b, side G d X u j (l, b) / d :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) fun b _ _ ↦
        div_nonneg (side_nonneg _ _ _) hd.le
    have hω : 0 < 2 / (2 - t) := div_pos two_pos (by linarith)
    have hω2 : 2 / (2 - t) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h5 := mul_le_mul_of_nonneg_right hB hω.le
    have h6 : (2 - nb G d u l - t) * (2 / (2 - t)) = 2 - nb G d u l * (2 / (2 - t)) := by
      have : 2 - t ≠ 0 := by linarith
      field_simp
      ring
    have h7 := mul_le_mul_of_nonneg_left hω2 ha0
    rw [h2]
    linarith
  · -- two blockers
    obtain ⟨l, m, hlm, hw2⟩ := card_eq_two.1 hc
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hwD (by simp [hw2]) e
    have hmD : m ∉ D := fun e ↦ disjoint_left.1 hwD (by simp [hw2]) e
    have hlj : l ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw2, e]; simp)
    have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw2, e]; simp)
    have hli : u.1 ≠ l := fun e ↦ hlD (e ▸ hi)
    have hmi : u.1 ≠ m := fun e ↦ hmD (e ▸ hi)
    have hbad : bad G X (j, c) = 2 := by simp [bad, hc]
    rw [hbad, hw2, sum_pair hlm]
    let S (l : ι) : Finset κ := {b | bl G X (l, b) = ∅ ∧ ¬ G.Adj u (l, b) ∧ ¬ G.Adj (j, c) (l, b)}
    have hS1 (l : ι) (hl : l ∉ D) :
        2 - L2 G d D X l - nb G d u l - nb G d (j, c) l ≤ (#(S l) : ℝ) / d := by
      have := free_two' (X := X) h hl u (j, c)
      have := L1_le_L2 (G := G) (d := d) (D := D) (X := X) l
      linarith
    have hS2 (l : ι) : (#(S l) : ℝ) / d ≤ 2 := by
      rw [div_le_iff₀ hd]
      have := card_le_univ (S l)
      rw [h.size] at this
      exact_mod_cast this
    have hn := nb_add_le h (j, c) hlm
    have hp1 := pairs_ge h (S l) (S m) l m
    have hp2 := pairs_ge h (S m) (S l) m l
    have hp3 : #{p ∈ S m ×ˢ S l | ¬ G.Adj (m, p.1) (l, p.2)} =
        #{p ∈ S l ×ˢ S m | ¬ G.Adj (l, p.1) (m, p.2)} := by
      refine card_equiv (Equiv.prodComm κ κ) fun p ↦ ?_
      simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        G.adj_comm (m, p.1)]
      tauto
    rw [hp3] at hp2
    have hP := pair_mass (p := 1 - (L2 G d D X l + nb G d u l) - (L2 G d D X m + nb G d u m))
      (hS2 l) (hS2 m) (by positivity) (by linarith [hS1 l hlD, hS1 m hmD]) hp1 hp2
    have hsum := sum_ge_of_inj (S := goal (G := G) F D X u j c) (f := fun Y ↦ two G d j X Y)
      (fun Y _ ↦ two_nonneg h j X Y) {p ∈ S l ×ˢ S m | ¬ G.Adj (l, p.1) (m, p.2)}
      (fun p ↦ update (update (update X l p.1) m p.2) j c) (x := 2 / (d : ℝ) ^ 2)
      (fun p _ q _ e ↦ by
        have e1 := congrFun e l
        have e2 := congrFun e m
        simp only [ne_eq, hlj, hmj, hlm, not_false_eq_true, update_of_ne, update_self] at e1 e2
        exact Prod.ext e1 e2) fun p hp ↦ by
        simp only [S, mem_filter, mem_product, mem_univ, true_and] at hp
        obtain ⟨⟨⟨p1, p2, p3⟩, q1, q2, q3⟩, hpq⟩ := hp
        have hY := put h (put h (put h hX (bl_eq_empty.1 p1)) (j := m) (c := p.2)
          (unblocked_update (fun e ↦ hpq e.symm) fun k _ ↦ bl_eq_empty.1 q1 k)) (j := j) (c := c)
          (unblocked_update q3 fun k hk ↦ by
            by_cases e : k = l
            · subst e; simpa using p3
            · rw [update_of_ne e]; exact wX k (by simp [hw2, e, hk]))
        refine ⟨?_, ?_⟩
        · simp only [goal, mem_filter]
          refine ⟨hY, by simp, by simp [hui, hli, hmi],
            (((Kept.refl _).put hlD _).put hmD _).put hj c, ?_⟩
          refine unblocked_update huc fun k hk ↦ ?_
          by_cases e1 : k = m
          · subst e1; simpa using q2
          rw [update_of_ne e1]
          by_cases e2 : k = l
          · subst e2; simpa using p2
          rw [update_of_ne e2]
          exact uX k hk
        · refine two_ge_fork h hlj hmj hlm (fun k hk ↦ ?_) ?_ ?_
          · simp only [mem_insert, mem_singleton, not_or] at hk
            rw [update_of_ne hk.1, update_of_ne hk.2.2, update_of_ne hk.2.1]
          · simpa using mem_bl.1 (by simp [hw2] : l ∈ bl G X (j, c))
          · simpa using mem_bl.1 (by simp [hw2] : m ∈ bl G X (j, c))
    refine le_trans ?_ hsum
    have h8 (l) : 0 ≤ ∑ b, side G d X u j (l, b) / d :=
      sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le
    have e : ∀ a : ℝ, a * (2 / (d : ℝ) ^ 2) = 2 * (a / d ^ 2) := by intro a; ring
    rw [e]
    linarith [h8 l, h8 m, nb_nonneg (G := G) (d := d) u l, nb_nonneg (G := G) (d := d) u m]
  · have : (3 : ℝ) ≤ bad G X (j, c) := by unfold bad; exact_mod_cast hc
    linarith

/-- The transversals to which the steps with the new label `a` of the root `i` lead. -/
def arrive (F : Finset (ι → κ)) (D : Finset ι) (X : ι → κ) (i : ι) (a : κ) : Finset (ι → κ) :=
  {Y ∈ F | Y i = a ∧ Kept D X i Y}

end

end MoreTransversals
