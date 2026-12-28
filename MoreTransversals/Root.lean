module

public import MoreTransversals.Forward

@[expose] public section

/-!
# The root: free labels and labels with one blocker
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (i : ι) (X Y : ι → κ)

/-! The five parts of `three`. -/

def part0 : ℝ := if Same {i} X Y then 4 else 0

def part1 : ℝ :=
  ∑ j, (if j ≠ i ∧ G.Adj (i, Y i) (j, X j) then two G d j X (update Y i (X i)) / d else 0)

def part2 : ℝ :=
  ∑ j, ∑ l, (if (j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ Same {i, j, l} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧
    G.Adj (i, Y i) (l, X l) then pairWeight G d (i, Y i) j l / (d : ℝ) ^ 2 else 0)

def part3 : ℝ :=
  ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧
    G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (j, Y j) (m, X m) then
      pairWeight G d (i, Y i) j l / (d : ℝ) ^ 3 else 0)

def part4 : ℝ :=
  ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧
    G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (i, Y i) (m, X m) then
      1 / 3 / (d : ℝ) ^ 3 else 0)

theorem three_eq : three G d i X Y =
    part0 i X Y + part1 G d i X Y + part2 G d i X Y + part3 G d i X Y + part4 G d i X Y := rfl

variable {G d i X Y} {D : Finset ι} {F : Finset (ι → κ)} {j l m : ι} {a : κ}

omit [Fintype κ] in
theorem part0_nonneg : 0 ≤ part0 i X Y := by unfold part0; split_ifs <;> norm_num

omit [Fintype κ] in
theorem part4_nonneg : 0 ≤ part4 G d i X Y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

section

variable (h : Closed G d F)
include h

theorem part1_nonneg : 0 ≤ part1 G d i X Y := sum_nonneg fun j _ ↦ by
  split_ifs
  · exact div_nonneg (two_nonneg h _ _ _) h.d_pos.le
  · rfl

theorem part2_term_nonneg (j l : ι) :
    0 ≤ if (j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ Same {i, j, l} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧
      G.Adj (i, Y i) (l, X l) then pairWeight G d (i, Y i) j l / (d : ℝ) ^ 2 else 0 := by
  have := h.d_pos
  split_ifs with e
  · exact div_nonneg (pairWeight_nonneg h _ e.1.2.2.1) (by positivity)
  · rfl

theorem part2_nonneg : 0 ≤ part2 G d i X Y :=
  sum_nonneg fun j _ ↦ sum_nonneg fun l _ ↦ part2_term_nonneg h j l

theorem part3_term_nonneg (j l m : ι) :
    0 ≤ if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧
      G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (j, Y j) (m, X m) then
        pairWeight G d (i, Y i) j l / (d : ℝ) ^ 3 else 0 := by
  have := h.d_pos
  split_ifs with e
  · exact div_nonneg (pairWeight_nonneg h _ e.1.1.2.2.2) (by positivity)
  · rfl

theorem part3_nonneg : 0 ≤ part3 G d i X Y :=
  sum_nonneg fun j _ ↦ sum_nonneg fun l _ ↦ sum_nonneg fun m _ ↦ part3_term_nonneg h j l m

theorem three_nonneg : 0 ≤ three G d i X Y := by
  rw [three_eq]
  linarith [part0_nonneg (i := i) (X := X) (Y := Y), part1_nonneg (i := i) (X := X) (Y := Y) h,
    part2_nonneg (i := i) (X := X) (Y := Y) h, part3_nonneg (i := i) (X := X) (Y := Y) h,
    part4_nonneg (G := G) (d := d) (i := i) (X := X) (Y := Y)]

omit [DecidableEq κ] in
/-- One label is the only blocker of labels of mass at most one. -/
theorem sum_only_blocker (m : ι) :
    ∑ l, ∑ b, (if bl G X (l, b) = {m} then (1 : ℝ) else 0) / d ≤ 1 := by
  have hd := h.d_pos
  have h1 := h.blocked_le X m
  have h2 : ∑ l, ∑ b, (if bl G X (l, b) = {m} then (1 : ℝ) else 0) / d ≤
      ∑ v : ι × κ, (if m ∈ bl G X v then (1 : ℝ) else 0) / d := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun l _ ↦ sum_le_sum fun b _ ↦ div_le_div_of_nonneg_right ?_ hd.le
    split_ifs with e1 e2 e2
    · rfl
    · exact absurd (e1 ▸ mem_singleton_self m) e2
    · norm_num
    · rfl
  refine h2.trans ?_
  rw [← sum_div, show (∑ v : ι × κ, if m ∈ bl G X v then (1 : ℝ) else 0) = (#{v | m ∈ bl G X v} : ℕ) by
    rw [card_filter]; push_cast; rfl, div_le_one hd]
  exact_mod_cast h1

/-- **One blocker.** -/
theorem root_one (hX : X ∈ F) (hi : i ∈ D) (hj : j ∉ D) (hu : bl G X (i, a) = {j}) :
    3 - L3 G d D X j ≤ ∑ Y ∈ arrive F D X i a, part1 G d i X Y := by
  classical
  have hd := h.d_pos
  have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
  let T : Finset (ι → κ) := {Y ∈ F | Y i = X i ∧ Kept D X i Y ∧ ∀ k, ¬ G.Adj (i, a) (k, Y k)}
  have h1 : ∑ Y ∈ T, two G d j X Y / d ≤ ∑ Y ∈ arrive F D X i a, part1 G d i X Y := by
    refine sum_ge_of_inj' (fun Y _ ↦ part1_nonneg h) T (fun Y ↦ update Y i a)
      (fun Y hY Z hZ e ↦ ?_) fun Y hY ↦ ?_
    · simp only [T, mem_filter] at hY hZ
      funext k
      by_cases hk : k = i
      · rw [hk, hY.2.1, hZ.2.1]
      · simpa [hk] using congrFun e k
    · simp only [T, mem_filter] at hY
      refine ⟨mem_filter.2 ⟨put h hY.1 hY.2.2.2, by simp, hY.2.2.1.root a⟩, ?_⟩
      have h2 := single_le_sum (f := fun j ↦ (if j ≠ i ∧ G.Adj (i, update Y i a i) (j, X j) then
        two G d j X (update (update Y i a) i (X i)) / d else 0)) (fun j _ ↦ by
          split_ifs
          · exact div_nonneg (two_nonneg h _ _ _) hd.le
          · rfl) (mem_univ j)
      refine le_trans (le_of_eq ?_) h2
      have h3 : G.Adj (i, a) (j, X j) := mem_bl.1 (hu ▸ mem_singleton_self j)
      have h4 : update (update Y i a) i (X i) = Y := by
        rw [update_idem, ← hY.2.1, update_eq_self]
      rw [h4]
      simp [hij.symm, h3]
  refine le_trans ?_ h1
  let B : Finset κ := {c | ¬ G.Adj (i, a) (j, c)}
  have h2 : ∑ c ∈ B, (3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c),
      (L2 G d D X l + 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d)) / d ≤
        ∑ Y ∈ T, two G d j X Y / d := by
    rw [← sum_fiberwise T fun Y ↦ Y j]
    refine le_trans (sum_le_sum fun c hc ↦ ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      fun c _ _ ↦ sum_nonneg fun Y _ ↦ div_nonneg (two_nonneg h j X Y) hd.le)
    have h3 := two_forward (u := (i, a)) h hX hi hj hu (c := c) (by simpa [B] using hc)
    refine (div_le_div_of_nonneg_right h3 hd.le).trans (le_of_eq ?_)
    rw [sum_div]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext Y
    simp only [goal, T, mem_filter]
    tauto
  refine le_trans ?_ h2
  set s := nb G d (i, a) j with hs
  let f : ι → ℝ := fun l ↦ 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d
  have hf (l) : 0 ≤ f l := add_nonneg (mul_nonneg zero_le_two (nb_nonneg _ _))
    (sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le)
  let g : κ → ℝ := fun c ↦ bad G X (j, c) + 2 * hit G D X (j, c) +
    charge G X (L2 G d D X) (j, c)
  have hg (c) : 0 ≤ g c := add_nonneg (add_nonneg (bad_nonneg _)
    (mul_nonneg zero_le_two (hit_nonneg _))) (charge_nonneg L2_nonneg _)
  have h3 : ∑ c ∈ B, (3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c),
      (L2 G d D X l + 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d)) / d =
      3 * ((#B : ℝ) / d) - (∑ c ∈ B, g c / d + ∑ c ∈ B, (∑ l ∈ bl G X (j, c), f l) / d) := by
    rw [← sum_add_distrib, show 3 * ((#B : ℝ) / d) = ∑ c ∈ B, 3 / (d : ℝ) by
      rw [sum_const, nsmul_eq_mul]; ring, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    have : ∑ l ∈ bl G X (j, c), (L2 G d D X l + 2 * nb G d (i, a) l +
        ∑ b, side G d X (i, a) j (l, b) / d) =
          charge G X (L2 G d D X) (j, c) + ∑ l ∈ bl G X (j, c), f l := by
      rw [charge, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by simp only [f]; ring
    rw [this]
    simp only [g]
    ring
  have h4 : ∑ c ∈ B, g c / d ≤ L3 G d D X j := by
    rw [L3, row, ite_eq_right hj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun c _ _ ↦ div_nonneg (hg c) hd.le
  have ha1 : ∑ l ∈ univ.erase j, nb G d (i, a) l ≤ 1 - s := by
    rw [sum_erase_eq_sub (mem_univ j)]
    linarith [sum_nb_le h (i, a)]
  have h5 : ∑ c ∈ B, (∑ l ∈ bl G X (j, c), f l) / d ≤ 3 * (1 - s) := by
    calc
      _ ≤ ∑ c, (∑ l ∈ bl G X (j, c), f l) / d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B) fun c _ _ ↦
          div_nonneg (sum_nonneg fun l _ ↦ hf l) hd.le
      _ = ∑ l, f l * nb G d (l, X l) j := sum_blockers f j
      _ = ∑ l ∈ univ.erase j, f l * nb G d (l, X l) j := by
        rw [← add_sum_erase univ _ (mem_univ j), nb_self h (j, X j), mul_zero, zero_add]
      _ ≤ ∑ l ∈ univ.erase j, f l := sum_le_sum fun l _ ↦
        mul_le_of_le_one_right (hf l) (nb_le_one h _ _)
      _ = 2 * ∑ l ∈ univ.erase j, nb G d (i, a) l +
          ∑ l ∈ univ.erase j, ∑ b, side G d X (i, a) j (l, b) / d := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ 2 * (1 - s) + (1 - s) := by
        refine add_le_add (by linarith) (le_trans ?_ ha1)
        calc
          _ ≤ ∑ l, ∑ b, side G d X (i, a) j (l, b) / d :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦
              sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le
          _ = ∑ m, ∑ l, ∑ b, (if m ≠ j ∧ bl G X (l, b) = {m} then nb G d (i, a) m else 0) / d := by
            simp only [side, sum_div]
            rw [sum_comm]
            simp only [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
            rw [sum_comm]
          _ = ∑ m ∈ univ.erase j, nb G d (i, a) m *
              ∑ l, ∑ b, (if bl G X (l, b) = {m} then (1 : ℝ) else 0) / d := by
            rw [← filter_ne', sum_filter]
            refine sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m ≠ j
            · rw [ite_eq_left hm, mul_sum]
              refine sum_congr rfl fun l _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun b _ ↦ ?_
              by_cases hb : bl G X (l, b) = {m}
              · rw [ite_eq_left ⟨hm, hb⟩, ite_eq_left hb]; ring
              · rw [ite_eq_right (fun e ↦ hb e.2), ite_eq_right hb]; ring
            · simp [hm]
          _ ≤ _ := sum_le_sum fun m _ ↦
            mul_le_of_le_one_right (nb_nonneg _ _) (sum_only_blocker h m)
      _ = _ := by ring
  have h6 : 2 - s ≤ (#B : ℝ) / d := by
    have := clear_two h (i, a) (j, X j) j
    rw [nb_self h (j, X j), sub_zero] at this
    refine this.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_))
      hd.le)
    simp only [B, mem_filter] at hc ⊢
    tauto
  rw [h3]
  linarith

end

end

end MoreTransversals
