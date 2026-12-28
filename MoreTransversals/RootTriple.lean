module

public import MoreTransversals.Root
public import MoreTransversals.ThreeSets

@[expose] public section

/-!
# The root: labels with three blockers
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a : κ} {u : ι × κ}

variable (h : Closed G d F)
include h

omit [Fintype ι] [DecidableEq ι] h in
theorem ite_deg (S : Finset κ) (v : ι × κ) (l : ι) :
    ∑ c, (if c ∈ S then 1 / (d : ℝ) else 0) * (if G.Adj v (l, c) then 1 else 0) ≤
      nb G d v l := by
  classical
  rw [show nb G d v l = nb G d v l * 1 by ring, ← sum_adj]
  refine sum_le_sum fun c _ ↦ ?_
  split_ifs <;> simp

/-- Three sets of labels in different rows. -/
def sets (S T U : Finset κ) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) : Three κ κ κ where
  a c := if c ∈ S then 1 / (d : ℝ) else 0
  b c := if c ∈ T then 1 / (d : ℝ) else 0
  c c := if c ∈ U then 1 / (d : ℝ) else 0
  f x y := if G.Adj (j, x) (l, y) then 1 else 0
  g x z := if G.Adj (j, x) (m, z) then 1 else 0
  h y z := if G.Adj (l, y) (m, z) then 1 else 0
  a0 _ := by positivity
  b0 _ := by positivity
  c0 _ := by positivity
  f0 _ _ := by positivity
  g0 _ _ := by positivity
  h0 _ _ := by positivity
  f1 _ _ := by split_ifs <;> norm_num
  g1 _ _ := by split_ifs <;> norm_num
  h1 _ _ := by split_ifs <;> norm_num
  da x := (add_le_add (ite_deg T (j, x) l) (ite_deg U (j, x) m)).trans (nb_add_le h (j, x) hlm)
  db y := by
    simp only [G.adj_comm (j, _) (l, y)]
    exact (add_le_add (ite_deg S (l, y) j) (ite_deg U (l, y) m)).trans (nb_add_le h (l, y) hjm)
  dc z := by
    simp only [G.adj_comm (j, _) (m, z), G.adj_comm (l, _) (m, z)]
    exact (add_le_add (ite_deg S (m, z) j) (ite_deg T (m, z) l)).trans (nb_add_le h (m, z) hjl)

/-- The triples without an edge. -/
def triples (_h : Closed G d F) (S T U : Finset κ) (j l m : ι) : Finset (κ × κ × κ) :=
  {p | (p.1 ∈ S ∧ p.2.1 ∈ T ∧ p.2.2 ∈ U) ∧ ¬ G.Adj (j, p.1) (l, p.2.1) ∧
    ¬ G.Adj (j, p.1) (m, p.2.2) ∧ ¬ G.Adj (l, p.2.1) (m, p.2.2)}

theorem triples_ge (S T U : Finset κ) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    ((#S : ℝ) / d + #T / d + #U / d - 4) / 2 ≤ (#(triples h S T U j l m) : ℝ) / d ^ 3 := by
  have hd := h.d_pos
  have hs (S : Finset κ) : ∑ c, (if c ∈ S then 1 / (d : ℝ) else 0) = (#S : ℝ) / d := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
  have h2 (S : Finset κ) : (#S : ℝ) / d ≤ 2 := by
    rw [div_le_iff₀ hd]
    have := card_le_univ S
    rw [h.size] at this
    exact_mod_cast this
  have h3 := (sets h S T U hjl hjm hlm).le_mass (by simp only [sets, hs]; exact h2 S)
    (by simp only [sets, hs]; exact h2 T) (by simp only [sets, hs]; exact h2 U)
  simp only [Three.mass, sets, hs] at h3
  refine h3.trans (le_of_eq ?_)
  rw [triples, card_filter, Nat.cast_sum, sum_div, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  by_cases a1 : x ∈ S <;> by_cases a2 : y ∈ T <;> by_cases a3 : z ∈ U <;>
    by_cases a4 : G.Adj (j, x) (l, y) <;> by_cases a5 : G.Adj (j, x) (m, z) <;>
    by_cases a6 : G.Adj (l, y) (m, z) <;> simp [a1, a2, a3, a4, a5, a6]
  ring

/-- **Three blockers.** -/
theorem root_three (hX : X ∈ F) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hm : m ∉ D)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) (hu : bl G X (i, a) = {j, l, m}) :
    1 - L3 G d D X j - L3 G d D X l - L3 G d D X m ≤ ∑ Y ∈ arrive F D X i a, part4 G d i X Y := by
  have hd := h.d_pos
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  have him : m ≠ i := fun e ↦ hm (e ▸ hi)
  let S (j : ι) : Finset κ :=
    {c | bl G X (j, c) = ∅ ∧ ¬ G.Adj (i, a) (j, c) ∧ ¬ G.Adj (j, X j) (j, c)}
  have hS (j : ι) (hj : j ∉ D) : 2 - L3 G d D X j - nb G d (i, a) j ≤ (#(S j) : ℝ) / d := by
    have h1 := free_two' (X := X) h hj (i, a) (j, X j)
    rw [nb_self h (j, X j)] at h1
    linarith [L1_le_L2 (G := G) (d := d) (D := D) (X := X) j,
      L2_le_L3 (G := G) (d := d) (D := D) (X := X) j]
  have h1 := triples_ge h (S j) (S l) (S m) hjl hjm hlm
  have h2 : nb G d (i, a) j + nb G d (i, a) l + nb G d (i, a) m ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (subset_univ {j, l, m})
      fun k _ _ ↦ nb_nonneg _ _).trans (sum_nb_le h (i, a)))
    rw [sum_insert (by simp [hjl, hjm]), sum_pair hlm, add_assoc]
  have h3 : (#(triples h (S j) (S l) (S m) j l m) : ℝ) * (2 / (d : ℝ) ^ 3) ≤
      ∑ Y ∈ arrive F D X i a, part4 G d i X Y := by
    refine sum_ge_of_inj (fun Y _ ↦ part4_nonneg) _
      (fun p ↦ update (update (update (update X j p.1) l p.2.1) m p.2.2) i a)
        (fun p _ q _ e ↦ ?_) fun p hp ↦ ?_
    · have e1 := congrFun e j
      have e2 := congrFun e l
      have e3 := congrFun e m
      simp only [ne_eq, hij, hil, him, hjl, hjm, hlm, not_false_eq_true, update_of_ne,
        update_self] at e1 e2 e3
      exact Prod.ext e1 (Prod.ext e2 e3)
    · simp only [triples, S, mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨⟨p1, p2, -⟩, ⟨q1, q2, -⟩, r1, r2, -⟩, hpq, hpr, hqr⟩ := hp
      have hY1 := put h hX (bl_eq_empty.1 p1)
      have hY2 := put h hY1 (j := l) (c := p.2.1)
        (unblocked_update (fun e ↦ hpq e.symm) fun k _ ↦ bl_eq_empty.1 q1 k)
      have hY3 := put h hY2 (j := m) (c := p.2.2)
        (unblocked_update (fun e ↦ hqr e.symm) fun k _ ↦
          unblocked_update (fun e ↦ hpr e.symm) (fun k _ ↦ bl_eq_empty.1 r1 k) k)
      have hY4 := put h hY3 (j := i) (c := a) (unblocked_update r2 fun k hk ↦ by
        by_cases e : k = l
        · subst e; simpa using q2
        rw [update_of_ne e]
        by_cases e' : k = j
        · subst e'; simpa using p2
        rw [update_of_ne e']
        exact not_adj_of_bl hu.subset (by simp [hk, e, e']))
      refine ⟨mem_filter.2 ⟨hY4, by simp,
        ((((Kept.refl _).put hj _).put hl _).put hm _).root a⟩, ?_⟩
      set Y := update (update (update (update X j p.1) l p.2.1) m p.2.2) i a
      have hYi : Y i = a := by simp [Y]
      have a1 : G.Adj (i, a) (j, X j) := mem_bl.1 (by simp [hu])
      have a2 : G.Adj (i, a) (l, X l) := mem_bl.1 (by simp [hu])
      have a3 : G.Adj (i, a) (m, X m) := mem_bl.1 (by simp [hu])
      have hs (S : Finset ι) (hS : S = {i, j, l, m}) : Same S X Y := fun k hk ↦ by
        rw [hS] at hk
        simp only [mem_insert, mem_singleton, not_or] at hk
        simp only [Y]
        rw [update_of_ne hk.1, update_of_ne hk.2.2.2, update_of_ne hk.2.2.1, update_of_ne hk.2.1]
      let six : Finset (ι × ι × ι) :=
        {(j, l, m), (j, m, l), (l, j, m), (l, m, j), (m, j, l), (m, l, j)}
      have hsix : #six = 6 := by
        simp only [six]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hjl, hjm, hlm, hjl.symm, hjm.symm, hlm.symm]
      have e4 : part4 G d i X Y = ∑ t : ι × ι × ι, (if ((t.1 ≠ i ∧ t.2.1 ≠ i ∧ t.2.2 ≠ i ∧
          t.1 ≠ t.2.1) ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ Same {i, t.1, t.2.1, t.2.2} X Y) ∧
            G.Adj (i, Y i) (t.1, X t.1) ∧ G.Adj (i, Y i) (t.2.1, X t.2.1) ∧
              G.Adj (i, Y i) (t.2.2, X t.2.2) then 1 / 3 / (d : ℝ) ^ 3 else 0) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun _ _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [e4]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ six) fun t _ _ ↦ by
        split_ifs <;> positivity)
      refine le_trans (le_of_eq ?_) (sum_le_sum (f := fun _ ↦ 1 / 3 / (d : ℝ) ^ 3)
        fun t ht ↦ ?_)
      · rw [sum_const, hsix, nsmul_eq_mul]
        push_cast
        ring
      · have ok (j l m : ι) (b1 : j ≠ i) (b2 : l ≠ i) (b3 : m ≠ i) (b4 : j ≠ l) (b5 : m ≠ j)
            (b6 : m ≠ l) (b7 : Same {i, j, l, m} X Y) (b8 : G.Adj (i, a) (j, X j))
            (b9 : G.Adj (i, a) (l, X l)) (b10 : G.Adj (i, a) (m, X m)) :
            1 / 3 / (d : ℝ) ^ 3 ≤ (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧
              Same {i, j, l, m} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧
                G.Adj (i, Y i) (m, X m) then 1 / 3 / (d : ℝ) ^ 3 else 0) := by
          rw [hYi, ite_eq_left ⟨⟨⟨b1, b2, b3, b4⟩, b5, b6, b7⟩, b8, b9, b10⟩]
        simp only [six, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ok j l m hij hil him hjl hjm.symm hlm.symm (hs _ rfl) a1 a2 a3
        · exact ok j m l hij him hil hjm hjl.symm hlm (hs _ (by rw [pair_comm m l])) a1 a3 a2
        · exact ok l j m hil hij him hjl.symm hlm.symm hjm.symm
            (hs _ (by rw [Finset.insert_comm l j])) a2 a1 a3
        · exact ok l m j hil him hij hlm hjl hjm
            (hs _ (by rw [pair_comm m j, Finset.insert_comm l j])) a2 a3 a1
        · exact ok m j l him hij hil hjm.symm hlm hjl.symm
            (hs _ (by rw [Finset.insert_comm m j, pair_comm m l])) a3 a1 a2
        · exact ok m l j him hil hij hlm.symm hjm hjl
            (hs _ (by rw [Finset.insert_comm m l, pair_comm m j, Finset.insert_comm l j])) a3 a2 a1
  refine le_trans ?_ h3
  have h4 : (#(triples h (S j) (S l) (S m) j l m) : ℝ) * (2 / (d : ℝ) ^ 3) =
      2 * ((#(triples h (S j) (S l) (S m) j l m) : ℝ) / d ^ 3) := by ring
  rw [h4]
  linarith [hS j hj, hS l hl, hS m hm]

end

end MoreTransversals
