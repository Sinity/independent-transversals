module

public import ConstantTen.Upper

@[expose] public section

/-!
# Steps with up to three helpers, seen from the new transversal

`X` is the old transversal and `Y` the new one. A step gives a new label to one row, the root, and
to at most three other rows, the helpers. The weights below depend only on the graph, on `Y`, and on
the rows that change. For a given `Y`, a given root and a given old label of the root the weights of
all possible `X` add up to at most `6` (two helpers) or `37 / 3` (three helpers), because the old
label of every helper is a neighbour of a label of `Y`.
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `X` and `Y` agree outside `S`. -/
def Same (S : Finset ι) (X Y : ι → κ) : Prop := ∀ k, k ∉ S → Y k = X k

instance (S : Finset ι) (X Y : ι → κ) : Decidable (Same S X Y) :=
  inferInstanceAs (Decidable (∀ k, k ∉ S → Y k = X k))

/-- A sum over transversals that are determined by some data. -/
theorem sum_back {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) [DecidablePred P]
    (e : α → β) (he : ∀ a b, P a → P b → e a = e b → a = b) {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ a, (if P a then g (e a) else 0) ≤ ∑ b, g b := by
  classical
  rw [← sum_filter]
  calc
    _ = ∑ b ∈ ({a | P a} : Finset α).image e, g b :=
      (sum_image fun a ha b hb h ↦ he a b (by simpa using ha) (by simpa using hb) h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ hg b

noncomputable section

variable (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ)

/-- The mass of the neighbours of `u` in row `j`. -/
def nb (u : ι × κ) (j : ι) : ℝ := deg G u j / d

/-- Steps with the root `j` and at most two helpers. -/
def two (j : ι) (X Y : ι → κ) : ℝ :=
  (if Same {j} X Y then 3 else 0) +
  ∑ l, (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj (j, Y j) (l, X l) then
    2 / (2 - nb G d (j, Y j) l) / d else 0) +
  ∑ l, ∑ m, (if (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (l, Y l) (m, X m) then 1 / (d : ℝ) ^ 2 else 0) +
  ∑ l, ∑ m, (if (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧ Same {j, l, m} X Y) ∧ G.Adj (j, Y j) (l, X l) ∧
    G.Adj (j, Y j) (m, X m) then 1 / (d : ℝ) ^ 2 else 0)

/-- The weight for two blockers in the rows `j` and `l`. -/
def pairWeight (u : ι × κ) (j l : ι) : ℝ := 2 / (2 - nb G d u j - nb G d u l)

/-- Steps with the root `i` and at most three helpers. -/
def three (i : ι) (X Y : ι → κ) : ℝ :=
  (if Same {i} X Y then 4 else 0) +
  ∑ j, (if j ≠ i ∧ G.Adj (i, Y i) (j, X j) then two G d j X (update Y i (X i)) / d else 0) +
  ∑ j, ∑ l, (if (j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ Same {i, j, l} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧
    G.Adj (i, Y i) (l, X l) then pairWeight G d (i, Y i) j l / (d : ℝ) ^ 2 else 0) +
  ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧
    G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (j, Y j) (m, X m) then
      pairWeight G d (i, Y i) j l / (d : ℝ) ^ 3 else 0) +
  ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧
    G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (i, Y i) (m, X m) then
      1 / 3 / (d : ℝ) ^ 3 else 0)

variable {G d} {F : Finset (ι → κ)}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem nb_nonneg (u : ι × κ) (j : ι) : 0 ≤ nb G d u j := by unfold nb; positivity

omit [DecidableEq κ] in
theorem sum_nb_le (h : Closed G d F) (u : ι × κ) : ∑ j, nb G d u j ≤ 1 := by
  unfold nb
  rw [← sum_div, div_le_one h.d_pos]
  exact_mod_cast h.sum_deg_le u

omit [DecidableEq κ] in
theorem nb_le_one (h : Closed G d F) (u : ι × κ) (j : ι) : nb G d u j ≤ 1 :=
  (single_le_sum (fun j _ ↦ nb_nonneg u j) (mem_univ j)).trans (sum_nb_le h u)

omit [DecidableEq κ] in
theorem nb_add_le (h : Closed G d F) (u : ι × κ) {j l : ι} (hjl : j ≠ l) :
    nb G d u j + nb G d u l ≤ 1 := by
  rw [← sum_pair hjl]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ nb_nonneg u j).trans
    (sum_nb_le h u)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The mass of the neighbours in one row, as a sum. -/
theorem sum_adj (u : ι × κ) (j : ι) (x : ℝ) :
    ∑ c, (if G.Adj u (j, c) then x / d else 0) = nb G d u j * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, nb, deg]
  ring

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Two transversals that agree outside `S` with a third one and in `S` with each other. -/
theorem same_ext {S : Finset ι} {X X' Y : ι → κ} (h : Same S X Y) (h' : Same S X' Y)
    (hS : ∀ k ∈ S, X k = X' k) : X = X' := by
  funext k
  by_cases hk : k ∈ S
  · exact hS k hk
  · rw [← h k hk, ← h' k hk]

theorem back_zero (j : ι) (v : κ) (Y : ι → κ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ X : ι → κ, (if X j = v then (if Same {j} X Y then x else 0) else 0) ≤ x := by
  have := sum_back (fun X : ι → κ ↦ X j = v ∧ Same {j} X Y) (fun _ ↦ ()) (fun X X' h h' _ ↦
    same_ext h.2 h'.2 (by simp [h.1, h'.1])) (g := fun _ ↦ x) fun _ ↦ hx
  simpa [ite_and] using this

theorem back_one (j l : ι) (v : κ) (Y : ι → κ) (p : κ → Prop) [DecidablePred p] {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ X : ι → κ, (if X j = v then (if l ≠ j ∧ Same {j, l} X Y ∧ p (X l) then x else 0) else 0) ≤
      ∑ c, if p c then x else 0 := by
  have := sum_back (fun X : ι → κ ↦ X j = v ∧ l ≠ j ∧ Same {j, l} X Y) (fun X ↦ X l)
    (fun X X' h h' e ↦ same_ext h.2.2 h'.2.2 (by simp [h.1, h'.1, e]))
    (g := fun c ↦ if p c then x else 0) fun _ ↦ by split_ifs <;> [exact hx; rfl]
  refine le_of_eq_of_le (sum_congr rfl fun X _ ↦ ?_) this
  by_cases h1 : X j = v <;> by_cases h2 : l ≠ j <;> by_cases h3 : Same {j, l} X Y <;>
    simp [h1, h2, h3]

theorem back_two (j l m : ι) (v : κ) (Y : ι → κ) (q : Prop) [Decidable q] (p : κ → κ → Prop)
    [∀ a b, Decidable (p a b)] {x : ℝ} (hx : 0 ≤ x) :
    ∑ X : ι → κ, (if X j = v then (if (q ∧ Same {j, l, m} X Y) ∧ p (X l) (X m) then x else 0)
      else 0) ≤ if q then ∑ a, ∑ b, (if p a b then x else 0) else 0 := by
  by_cases hq : q
  swap
  · simp [hq]
  have := sum_back (fun X : ι → κ ↦ X j = v ∧ Same {j, l, m} X Y) (fun X ↦ (X l, X m))
    (fun X X' h h' e ↦ same_ext h.2 h'.2 (by
      have := (Prod.mk.inj e).1; have := (Prod.mk.inj e).2
      simp [h.1, h'.1, *]))
    (g := fun c ↦ if p c.1 c.2 then x else 0) fun _ ↦ by split_ifs <;> [exact hx; rfl]
  rw [Fintype.sum_prod_type] at this
  rw [ite_eq_left hq]
  refine le_of_eq_of_le (sum_congr rfl fun X _ ↦ ?_) this
  by_cases h1 : X j = v <;> by_cases h3 : Same {j, l, m} X Y <;> simp [h1, h3, hq]

theorem back_three (i j l m : ι) (v : κ) (Y : ι → κ) (q : Prop) [Decidable q]
    (p : κ → κ → κ → Prop) [∀ a b c, Decidable (p a b c)] {x : ℝ} (hx : 0 ≤ x) :
    ∑ X : ι → κ, (if X i = v then
      (if (q ∧ Same {i, j, l, m} X Y) ∧ p (X j) (X l) (X m) then x else 0) else 0) ≤
      if q then ∑ a, ∑ b, ∑ c, (if p a b c then x else 0) else 0 := by
  by_cases hq : q
  swap
  · simp [hq]
  have := sum_back (fun X : ι → κ ↦ X i = v ∧ Same {i, j, l, m} X Y) (fun X ↦ (X j, X l, X m))
    (fun X X' h h' e ↦ same_ext h.2 h'.2 (by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      simp [h.1, h'.1, *]))
    (g := fun c ↦ if p c.1 c.2.1 c.2.2 then x else 0) fun _ ↦ by split_ifs <;> [exact hx; rfl]
  simp only [Fintype.sum_prod_type] at this
  rw [ite_eq_left hq]
  refine le_of_eq_of_le (sum_congr rfl fun X _ ↦ ?_) this
  by_cases h1 : X i = v <;> by_cases h3 : Same {i, j, l, m} X Y <;> simp [h1, h3, hq]

/-- The weights of the steps with at most two helpers. -/
theorem two_weights {t : ι → ℝ} (h0 : ∀ j, 0 ≤ t j) (h1 : ∑ j, t j ≤ 1) :
    ∑ l, t l * (2 / (2 - t l)) + ∑ l, ∑ m, (if l ≠ m then t l * t m else 0) ≤ 2 := by
  have hle (j) : t j ≤ 1 := (single_le_sum (fun i _ ↦ h0 i) (mem_univ j)).trans h1
  have h2 (l) : ∑ m, (if l ≠ m then t l * t m else 0) ≤ t l * (1 - t l) := by
    rw [← sum_filter, filter_ne, ← mul_sum, sum_erase_eq_sub (mem_univ l)]
    exact mul_le_mul_of_nonneg_left (by linarith) (h0 l)
  have h3 (l) : t l * (2 / (2 - t l)) ≤ t l * (1 + t l) := by
    refine mul_le_mul_of_nonneg_left ?_ (h0 l)
    rw [div_le_iff₀ (by linarith [hle l])]
    nlinarith [h0 l, hle l]
  calc
    _ ≤ ∑ l, t l * (1 + t l) + ∑ l, t l * (1 - t l) :=
      add_le_add (sum_le_sum fun l _ ↦ h3 l) (sum_le_sum fun l _ ↦ h2 l)
    _ = 2 * ∑ l, t l := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ 2 := by linarith

omit [Fintype ι] [Fintype κ] in
theorem ite_add4 (p : Prop) [Decidable p] (a b c e : ℝ) :
    (if p then a + b + c + e else 0) = (if p then a else 0) + (if p then b else 0) +
      (if p then c else 0) + (if p then e else 0) := by split_ifs <;> simp

/-- **Two helpers, backwards.** -/
theorem two_back (h : Closed G d F) (j : ι) (v : κ) (Y : ι → κ) :
    ∑ X : ι → κ, (if X j = v then two G d j X Y else 0) ≤ 6 := by
  have hd := h.d_pos
  set w := (j, Y j)
  have b0 := back_zero j v Y (by norm_num : (0 : ℝ) ≤ 3)
  have hW (l) : 0 ≤ 2 / (2 - nb G d w l) := div_nonneg zero_le_two (by linarith [nb_le_one h w l])
  have b1 : ∑ X : ι → κ, (if X j = v then ∑ l, (if l ≠ j ∧ Same {j, l} X Y ∧ G.Adj w (l, X l) then
      2 / (2 - nb G d w l) / d else 0) else 0) ≤ ∑ l, nb G d w l * (2 / (2 - nb G d w l)) := by
    simp only [ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    rw [← sum_adj]
    exact back_one j l v Y (fun c ↦ G.Adj w (l, c)) (div_nonneg (hW l) hd.le)
  have b2 : ∑ X : ι → κ, (if X j = v then ∑ l, ∑ m, (if (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧
      Same {j, l, m} X Y) ∧ G.Adj w (l, X l) ∧ G.Adj (l, Y l) (m, X m) then 1 / (d : ℝ) ^ 2 else 0)
        else 0) ≤ 1 := by
    simp only [ite_sum_zero]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun l _ ↦ ?_) (sum_nb_le h w)
    rw [sum_comm]
    have one (m) : ∑ X : ι → κ, (if X j = v then (if (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧
        Same {j, l, m} X Y) ∧ G.Adj w (l, X l) ∧ G.Adj (l, Y l) (m, X m) then 1 / (d : ℝ) ^ 2 else 0)
          else 0) ≤ nb G d w l * nb G d (l, Y l) m := by
      have := back_two j l m v Y (l ≠ j ∧ m ≠ j ∧ l ≠ m)
        (fun a b ↦ G.Adj w (l, a) ∧ G.Adj (l, Y l) (m, b)) (x := 1 / (d : ℝ) ^ 2) (by positivity)
      simp only [and_assoc] at this ⊢
      refine this.trans ?_
      have e : ∑ a, ∑ b, (if G.Adj w (l, a) ∧ G.Adj (l, Y l) (m, b) then 1 / (d : ℝ) ^ 2 else 0) =
          nb G d w l * nb G d (l, Y l) m := by
        have this (a : κ) : ∑ b, (if G.Adj w (l, a) ∧ G.Adj (l, Y l) (m, b) then 1 / (d : ℝ) ^ 2 else 0) =
            if G.Adj w (l, a) then nb G d (l, Y l) m / d else 0 := by
          by_cases ha : G.Adj w (l, a)
          · simp only [ha, true_and, ite_true]
            rw [show 1 / (d : ℝ) ^ 2 = 1 / d / d by ring, sum_adj]
            ring
          · simp [ha]
        simp only [this, sum_adj]
      rw [e]
      split_ifs
      · rfl
      · exact mul_nonneg (nb_nonneg _ _) (nb_nonneg _ _)
    refine (sum_le_sum fun m _ ↦ one m).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (nb_nonneg _ _) (sum_nb_le h _)
  have b3 : ∑ X : ι → κ, (if X j = v then ∑ l, ∑ m, (if (l ≠ j ∧ m ≠ j ∧ l ≠ m ∧
      Same {j, l, m} X Y) ∧ G.Adj w (l, X l) ∧ G.Adj w (m, X m) then 1 / (d : ℝ) ^ 2 else 0)
        else 0) ≤ ∑ l, ∑ m, (if l ≠ m then nb G d w l * nb G d w m else 0) := by
    simp only [ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    rw [sum_comm]
    refine sum_le_sum fun m _ ↦ ?_
    have := back_two j l m v Y (l ≠ j ∧ m ≠ j ∧ l ≠ m)
      (fun a b ↦ G.Adj w (l, a) ∧ G.Adj w (m, b)) (x := 1 / (d : ℝ) ^ 2) (by positivity)
    simp only [and_assoc] at this ⊢
    refine this.trans ?_
    have e : ∑ a, ∑ b, (if G.Adj w (l, a) ∧ G.Adj w (m, b) then 1 / (d : ℝ) ^ 2 else 0) =
        nb G d w l * nb G d w m := by
      have this (a : κ) : ∑ b, (if G.Adj w (l, a) ∧ G.Adj w (m, b) then 1 / (d : ℝ) ^ 2 else 0) =
          if G.Adj w (l, a) then nb G d w m / d else 0 := by
        by_cases ha : G.Adj w (l, a)
        · simp only [ha, true_and, ite_true]
          rw [show 1 / (d : ℝ) ^ 2 = 1 / d / d by ring, sum_adj]
          ring
        · simp [ha]
      simp only [this, sum_adj]
    rw [e]
    have : 0 ≤ nb G d w l * nb G d w m := mul_nonneg (nb_nonneg _ _) (nb_nonneg _ _)
    split_ifs <;> first | rfl | exact this | tauto
  have b4 := two_weights (fun j ↦ nb_nonneg (G := G) (d := d) w j) (sum_nb_le h w)
  simp only [two, ite_add4, sum_add_distrib]
  linarith

omit [DecidableEq κ] in
theorem pairWeight_nonneg (h : Closed G d F) (u : ι × κ) {j l : ι} (hjl : j ≠ l) :
    0 ≤ pairWeight G d u j l :=
  div_nonneg zero_le_two (by linarith [nb_add_le h u hjl])

theorem two_nonneg (h : Closed G d F) (j : ι) (X Y : ι → κ) : 0 ≤ two G d j X Y := by
  have hd := h.d_pos
  refine add_nonneg (add_nonneg (add_nonneg ?_ (sum_nonneg fun l _ ↦ ?_))
    (sum_nonneg fun l _ ↦ sum_nonneg fun m _ ↦ ?_)) (sum_nonneg fun l _ ↦ sum_nonneg fun m _ ↦ ?_)
  · split_ifs <;> norm_num
  · split_ifs
    · exact div_nonneg (div_nonneg zero_le_two (by linarith [nb_le_one h (j, Y j) l])) hd.le
    · rfl
  · split_ifs <;> positivity
  · split_ifs <;> positivity

/-- The weights for two blockers. -/
theorem pair_weights {t : ι → ℝ} (h0 : ∀ j, 0 ≤ t j) (h1 : ∑ j, t j ≤ 1) :
    ∑ j, ∑ l, (if j ≠ l then t j * t l * (2 / (2 - t j - t l)) else 0) ≤ 1 := by
  have hle (j) : t j ≤ 1 := (single_le_sum (fun i _ ↦ h0 i) (mem_univ j)).trans h1
  have hr (j) : t j / (1 - t j) * (1 - t j) ≤ t j := by
    rcases (hle j).eq_or_lt with h | h
    · rw [h]; norm_num
    · rw [div_mul_cancel₀ _ (by linarith)]
  have hr0 (j) : 0 ≤ t j / (1 - t j) := div_nonneg (h0 j) (by linarith [hle j])
  have h2 (j l) (hjl : j ≠ l) : t j * t l * (2 / (2 - t j - t l)) ≤
      t j / (1 - t j) * t l / 2 + t l / (1 - t l) * t j / 2 := by
    have h3 : t j + t l ≤ 1 := by
      rw [← sum_pair hjl]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ h0 i).trans h1
    have a0 := h0 j
    have b0 := h0 l
    generalize t j = a at *
    generalize t l = b at *
    rcases (by linarith : a ≤ 1).eq_or_lt with rfl | ha
    · have : b = 0 := by linarith
      simp [this]
    rcases (by linarith : b ≤ 1).eq_or_lt with rfl | hb
    · have : a = 0 := by linarith
      simp [this]
    have e : a / (1 - a) * b / 2 + b / (1 - b) * a / 2 - a * b * (2 / (2 - a - b)) =
        a * b * (a - b) ^ 2 / (2 * (1 - a) * (1 - b) * (2 - a - b)) := by
      have : 1 - a ≠ 0 := by linarith
      have : 1 - b ≠ 0 := by linarith
      have : 2 - a - b ≠ 0 := by linarith
      field_simp
      ring
    have : 0 ≤ a * b * (a - b) ^ 2 / (2 * (1 - a) * (1 - b) * (2 - a - b)) := by
      have : 0 < 1 - a := by linarith
      have : 0 < 1 - b := by linarith
      have : 0 < 2 - a - b := by linarith
      positivity
    linarith
  have h4 : ∑ j, ∑ l, (if j ≠ l then t j / (1 - t j) * t l / 2 else 0) ≤ 1 / 2 := by
    have this (j : ι) : ∑ l, (if j ≠ l then t j / (1 - t j) * t l / 2 else 0) ≤ t j / 2 := by
      rw [← sum_filter, filter_ne, ← sum_div, ← mul_sum, sum_erase_eq_sub (mem_univ j)]
      have := mul_le_mul_of_nonneg_left (by linarith : ∑ l, t l - t j ≤ 1 - t j) (hr0 j)
      linarith [hr j]
    refine (sum_le_sum fun j _ ↦ this j).trans ?_
    rw [← sum_div]
    linarith
  have h5 : ∑ j, ∑ l, (if j ≠ l then t l / (1 - t l) * t j / 2 else 0) =
      ∑ j, ∑ l, (if j ≠ l then t j / (1 - t j) * t l / 2 else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by simp only [ne_comm]
  calc
    _ ≤ ∑ j, ∑ l, ((if j ≠ l then t j / (1 - t j) * t l / 2 else 0) +
        (if j ≠ l then t l / (1 - t l) * t j / 2 else 0)) := by
      refine sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ ?_
      split_ifs with hjl
      · exact h2 j l hjl
      · simp
    _ ≤ 1 := by
      simp only [sum_add_distrib]
      rw [h5]
      linarith

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem sum_adj_two (u v : ι × κ) (l m : ι) (x : ℝ) :
    ∑ a, ∑ b, (if G.Adj u (l, a) ∧ G.Adj v (m, b) then x / (d : ℝ) ^ 2 else 0) =
      nb G d u l * nb G d v m * x := by
  have this (a : κ) : ∑ b, (if G.Adj u (l, a) ∧ G.Adj v (m, b) then x / (d : ℝ) ^ 2 else 0) =
      if G.Adj u (l, a) then nb G d v m * x / d else 0 := by
    by_cases ha : G.Adj u (l, a)
    · simp only [ha, true_and, ite_true]
      rw [show x / (d : ℝ) ^ 2 = x / d / d by ring, sum_adj]
      ring
    · simp [ha]
  simp only [this, sum_adj]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem sum_adj_three (u v w : ι × κ) (j l m : ι) (x : ℝ) :
    ∑ a, ∑ b, ∑ c, (if G.Adj u (j, a) ∧ G.Adj v (l, b) ∧ G.Adj w (m, c) then x / (d : ℝ) ^ 3
      else 0) = nb G d u j * nb G d v l * nb G d w m * x := by
  have this (a : κ) : ∑ b, ∑ c, (if G.Adj u (j, a) ∧ G.Adj v (l, b) ∧ G.Adj w (m, c) then
      x / (d : ℝ) ^ 3 else 0) =
      if G.Adj u (j, a) then nb G d v l * nb G d w m * x / d else 0 := by
    by_cases ha : G.Adj u (j, a)
    · simp only [ha, true_and, ite_true]
      rw [show x / (d : ℝ) ^ 3 = x / d / (d : ℝ) ^ 2 by ring, sum_adj_two]
      ring
    · simp [ha]
  simp only [this, sum_adj]
  ring

omit [Fintype ι] [Fintype κ] in
theorem ite_add5 (p : Prop) [Decidable p] (a b c e f : ℝ) :
    (if p then a + b + c + e + f else 0) = (if p then a else 0) + (if p then b else 0) +
      (if p then c else 0) + (if p then e else 0) + (if p then f else 0) := by
  split_ifs <;> simp

/-- **Three helpers, backwards.** -/
theorem three_back (h : Closed G d F) (i : ι) (v : κ) (Y : ι → κ) :
    ∑ X : ι → κ, (if X i = v then three G d i X Y else 0) ≤ 37 / 3 := by
  have hd := h.d_pos
  set u := (i, Y i)
  have b0 := back_zero i v Y (by norm_num : (0 : ℝ) ≤ 4)
  have b1 : ∑ X : ι → κ, (if X i = v then ∑ j, (if j ≠ i ∧ G.Adj u (j, X j) then
      two G d j X (update Y i (X i)) / d else 0) else 0) ≤ 6 := by
    simp only [ite_sum_zero]
    rw [sum_comm]
    have one (j) : ∑ X : ι → κ, (if X i = v then (if j ≠ i ∧ G.Adj u (j, X j) then
        two G d j X (update Y i (X i)) / d else 0) else 0) ≤ nb G d u j * 6 := by
      rw [← sum_adj]
      calc
        _ ≤ ∑ X : ι → κ, ∑ c, (if G.Adj u (j, c) then
            (if X j = c then two G d j X (update Y i v) else 0) / d else 0) := by
          refine sum_le_sum fun X _ ↦ ?_
          have h0 : 0 ≤ two G d j X (update Y i v) / d := div_nonneg (two_nonneg h _ _ _) hd.le
          have e : ∑ c, (if G.Adj u (j, c) then
              (if X j = c then two G d j X (update Y i v) else 0) / d else 0) =
              if G.Adj u (j, X j) then two G d j X (update Y i v) / d else 0 := by
            rw [sum_eq_single (X j) (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
            simp
          rw [e]
          by_cases h1 : X i = v
          · rw [ite_eq_left h1, h1]
            by_cases h2 : j ≠ i <;> by_cases h3 : G.Adj u (j, X j) <;> simp [h2, h3, h0]
          · rw [ite_eq_right h1]
            split_ifs
            · exact h0
            · rfl
        _ = ∑ c, (if G.Adj u (j, c) then
            (∑ X : ι → κ, if X j = c then two G d j X (update Y i v) else 0) / d else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun c _ ↦ ?_
          by_cases hc : G.Adj u (j, c)
          · simp only [hc, ite_true, sum_div]
          · simp [hc]
        _ ≤ _ := by
          refine sum_le_sum fun c _ ↦ ?_
          split_ifs
          · exact div_le_div_of_nonneg_right (two_back h j c _) hd.le
          · rfl
    refine (sum_le_sum fun j _ ↦ one j).trans ?_
    rw [← sum_mul]
    linarith [sum_nb_le h u]
  let t := fun j ↦ nb G d u j
  have ht (j) : 0 ≤ t j := nb_nonneg u j
  have hp := pair_weights ht (sum_nb_le h u)
  have b2 : ∑ X : ι → κ, (if X i = v then ∑ j, ∑ l, (if (j ≠ i ∧ l ≠ i ∧ j ≠ l ∧
      Same {i, j, l} X Y) ∧ G.Adj u (j, X j) ∧ G.Adj u (l, X l) then
        pairWeight G d u j l / (d : ℝ) ^ 2 else 0) else 0) ≤ 1 := by
    refine le_trans ?_ hp
    simp only [ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    by_cases hjl : j = l
    · simp [hjl]
    have := back_two i j l v Y (j ≠ i ∧ l ≠ i ∧ j ≠ l)
      (fun a b ↦ G.Adj u (j, a) ∧ G.Adj u (l, b)) (x := pairWeight G d u j l / (d : ℝ) ^ 2)
      (div_nonneg (pairWeight_nonneg h u hjl) (by positivity))
    simp only [and_assoc] at this ⊢
    refine this.trans ?_
    rw [sum_adj_two]
    have h1 : 0 ≤ nb G d u j * nb G d u l * pairWeight G d u j l :=
      mul_nonneg (mul_nonneg (ht j) (ht l)) (pairWeight_nonneg h u hjl)
    rw [ite_eq_left hjl]
    split_ifs
    · rfl
    · exact h1
  have b3 : ∑ X : ι → κ, (if X i = v then ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧
      m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧ G.Adj u (j, X j) ∧ G.Adj u (l, X l) ∧
        G.Adj (j, Y j) (m, X m) then pairWeight G d u j l / (d : ℝ) ^ 3 else 0) else 0) ≤ 1 := by
    refine le_trans ?_ hp
    simp only [ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun j _ ↦ ?_
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    by_cases hjl : j = l
    · simp [hjl]
    rw [sum_comm, ite_eq_left hjl]
    have h1 : 0 ≤ nb G d u j * nb G d u l * pairWeight G d u j l :=
      mul_nonneg (mul_nonneg (ht j) (ht l)) (pairWeight_nonneg h u hjl)
    have one (m) : ∑ X : ι → κ, (if X i = v then (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧
        m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧ G.Adj u (j, X j) ∧ G.Adj u (l, X l) ∧
          G.Adj (j, Y j) (m, X m) then pairWeight G d u j l / (d : ℝ) ^ 3 else 0) else 0) ≤
        nb G d (j, Y j) m * (nb G d u j * nb G d u l * pairWeight G d u j l) := by
      have := back_three i j l m v Y ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l)
        (fun a b c ↦ G.Adj u (j, a) ∧ G.Adj u (l, b) ∧ G.Adj (j, Y j) (m, c))
        (x := pairWeight G d u j l / (d : ℝ) ^ 3)
        (div_nonneg (pairWeight_nonneg h u hjl) (by positivity))
      simp only [and_assoc] at this ⊢
      refine this.trans ?_
      rw [sum_adj_three]
      split_ifs
      · exact le_of_eq (by ring)
      · exact mul_nonneg (nb_nonneg _ _) h1
    refine (sum_le_sum fun m _ ↦ one m).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left h1 (sum_nb_le h _)
  have b4 : ∑ X : ι → κ, (if X i = v then ∑ j, ∑ l, ∑ m, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧
      m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧ G.Adj u (j, X j) ∧ G.Adj u (l, X l) ∧
        G.Adj u (m, X m) then 1 / 3 / (d : ℝ) ^ 3 else 0) else 0) ≤ 1 / 3 := by
    simp only [ite_sum_zero]
    rw [sum_comm]
    have one (j l m) : ∑ X : ι → κ, (if X i = v then (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧
        m ≠ j ∧ m ≠ l ∧ Same {i, j, l, m} X Y) ∧ G.Adj u (j, X j) ∧ G.Adj u (l, X l) ∧
          G.Adj u (m, X m) then 1 / 3 / (d : ℝ) ^ 3 else 0) else 0) ≤
        t j * (t l * (t m * (1 / 3))) := by
      have := back_three i j l m v Y ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l)
        (fun a b c ↦ G.Adj u (j, a) ∧ G.Adj u (l, b) ∧ G.Adj u (m, c))
        (x := 1 / 3 / (d : ℝ) ^ 3) (by positivity)
      simp only [and_assoc] at this ⊢
      refine this.trans ?_
      rw [sum_adj_three]
      split_ifs
      · exact le_of_eq (by simp only [t]; ring)
      · have := ht j; have := ht l; have := ht m
        positivity
    have ht1 : ∑ j, t j ≤ 1 := sum_nb_le h u
    have ht0 : 0 ≤ ∑ j, t j := sum_nonneg fun j _ ↦ ht j
    calc
      _ ≤ ∑ j, ∑ l, ∑ m, t j * (t l * (t m * (1 / 3))) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_le_sum fun l _ ↦ ?_
        rw [sum_comm]
        exact sum_le_sum fun m _ ↦ one j l m
      _ = (∑ j, t j) * ((∑ j, t j) * ((∑ j, t j) * (1 / 3))) := by
        simp only [← mul_sum, ← sum_mul]
      _ ≤ 1 * (1 * (1 * (1 / 3))) := by gcongr
      _ = _ := by norm_num
  simp only [three, ite_add5, sum_add_distrib]
  linarith

end

end MoreTransversals
