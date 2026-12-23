module

public import SoftConflicts.Link
public import SoftConflicts.Third

@[expose] public section

/-!
# Rounding to halves of rows

`Halves R V` is a system in which linked rows are joined by all pairs of a half of one row and a
half of the other, and the halves of a row that belong to different links are disjoint.
`exists_halves`: every system is close to one of this kind.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators Classical

/-- Links between halves of rows. -/
structure Halves (R V : Type*) [Fintype V] where
  link : R → R → Prop
  half : R → R → Finset V
  link_symm : ∀ i j, link i j → link j i
  irrefl : ∀ i, ¬ link i i
  card_half : ∀ i j, link i j → 2 * #(half i j) = Fintype.card V
  disj : ∀ i j k, link i j → link i k → j ≠ k → Disjoint (half i j) (half i k)

variable {R V : Type*} [Fintype V]

namespace Halves

variable (H : Halves R V)

/-- The conflicts of the links. -/
noncomputable def c (i j : R) (a b : V) : ℝ :=
  if H.link i j then ind (H.half i j) a * ind (H.half j i) b else 0

theorem share_half [Nonempty V] {i j : R} (h : H.link i j) : share (H.half i j) = 1 / 2 := by
  have h2 : (2 : ℝ) * #(H.half i j) = Fintype.card V := by exact_mod_cast H.card_half i j h
  have h3 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [share_eq, ← h2]
  field_simp
  exact div_self (by linarith)

theorem part_eq [Nonempty V] (i j : R) (a : V) :
    part H.c i j a = if H.link i j then ind (H.half i j) a / 2 else 0 := by
  unfold part c
  split_ifs with h
  · rw [← mul_expect]
    change _ * share _ = _
    rw [H.share_half (H.link_symm i j h)]
    ring
  · exact expect_const_zero _

/-- At most two rows are linked to a row. -/
theorem card_link_le [Fintype R] [Nonempty V] (i : R) : #{j | H.link i j} ≤ 2 := by
  have h1 : ∑ j ∈ univ.filter (H.link i), #(H.half i j) ≤ Fintype.card V := by
    rw [← card_biUnion fun j hj k hk h =>
      H.disj i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2 h]
    exact card_le_univ _
  have h2 : ∑ j ∈ univ.filter (H.link i), 2 * #(H.half i j) =
      #{j | H.link i j} * Fintype.card V := by
    rw [sum_congr rfl fun j hj => H.card_half i j (mem_filter.mp hj).2, sum_const, smul_eq_mul]
  rw [← mul_sum] at h2
  have h3 : 0 < Fintype.card V := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_right (by omega) h3

/-- The system of the links. -/
noncomputable def sys [Fintype R] [Nonempty V] : Sys R V where
  c := H.c
  symm i j a b := by
    unfold c
    by_cases h : H.link i j
    · rw [ite_eq_left h, ite_eq_left (H.link_symm i j h), mul_comm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (H.link_symm j i h')]
  diag i a b := ite_eq_right (H.irrefl i)
  nonneg i j a b := by
    unfold c
    split_ifs
    exacts [mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _), le_rfl]
  le_one i j a b := by
    unfold c
    split_ifs
    exacts [(mul_le_of_le_one_right (ind_nonneg _ _) (ind_le_one _ _)).trans (ind_le_one _ _),
      zero_le_one]
  load_le i a := by
    change ∑ j, part H.c i j a ≤ 1 / 2
    simp only [part_eq]
    by_cases h : ∃ j, H.link i j ∧ a ∈ H.half i j
    · obtain ⟨j, hj, ha⟩ := h
      rw [sum_eq_single j]
      · rw [ite_eq_left hj]
        linarith [ind_le_one (H.half i j) a]
      · intro k _ hk
        split_ifs with h
        · rw [ind, ite_eq_right (disjoint_left.mp (H.disj i j k hj h hk.symm) ha), zero_div]
        · rfl
      · simp
    · push Not at h
      rw [sum_eq_zero]
      · norm_num
      · intro j _
        split_ifs with hj
        · rw [ind, ite_eq_right (h j hj), zero_div]
        · rfl

end Halves

/-! ### The choice of the halves -/

/-- `A` has `d` labels and is contained in `X` or contains it. -/
def Nearest (d : ℕ) (X A : Finset V) : Prop := #A = d ∧ (A ⊆ X ∨ X ⊆ A)

theorem Nearest.expect_abs [Nonempty V] {d : ℕ} (hd : Fintype.card V = 2 * d) {X A : Finset V}
    (h : Nearest d X A) : 𝔼 a, |ind X a - ind A a| = |share X - 1 / 2| := by
  have hA : share A = 1 / 2 := by
    have h3 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [share_eq, h.1]
    rw [hd] at h3 ⊢
    push_cast at h3 ⊢
    field_simp
    exact div_self (by linarith)
  have h0 : ∀ {A B : Finset V}, A ⊆ B → ∀ a, 0 ≤ ind B a - ind A a := fun h a => by
    unfold ind
    split_ifs with h1 h2 h2
    all_goals first | exact absurd (h ‹_›) ‹_› | norm_num
  rcases h.2 with h | h
  · rw [← hA, share, share, ← expect_sub_distrib,
      abs_of_nonneg (expect_nonneg fun a _ => h0 h a)]
    exact expect_congr rfl fun a _ => abs_of_nonneg (h0 h a)
  · rw [← hA, abs_sub_comm, share, share, ← expect_sub_distrib,
      abs_of_nonneg (expect_nonneg fun a _ => h0 h a)]
    exact expect_congr rfl fun a _ => by rw [abs_sub_comm, abs_of_nonneg (h0 h a)]

theorem exists_nearest {d : ℕ} (hd : Fintype.card V = 2 * d) (X : Finset V) :
    ∃ A, Nearest d X A := by
  rcases le_total #X d with h | h
  · obtain ⟨A, h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ X) h
      (by rw [card_univ]; omega)
    exact ⟨A, h2, .inr h1⟩
  · obtain ⟨A, h1, h2⟩ := exists_subset_card_eq h
    exact ⟨A, h2, .inl h1⟩

theorem exists_nearest_pair {d : ℕ} (hd : Fintype.card V = 2 * d) {X Y : Finset V}
    (h : Disjoint X Y) : ∃ A B, Nearest d X A ∧ Nearest d Y B ∧ Disjoint A B := by
  have key : ∀ {X Y : Finset V}, Disjoint X Y → #Y ≤ d →
      ∃ A B, Nearest d X A ∧ Nearest d Y B ∧ Disjoint A B := by
    intro X Y h hY
    have hc : ∀ {A : Finset V}, #A = d → #Aᶜ = d := fun h => by rw [card_compl]; omega
    have hXY : X ⊆ Yᶜ := subset_compl_iff_disjoint_right.mpr h
    rcases le_total #X d with hX | hX
    · obtain ⟨A, h1, h2, h3⟩ := exists_subsuperset_card_eq hXY hX (by rw [card_compl]; omega)
      exact ⟨A, Aᶜ, ⟨h3, .inr h1⟩, ⟨hc h3, .inr (subset_compl_comm.mp h2)⟩, disjoint_compl_right⟩
    · obtain ⟨A, h1, h2⟩ := exists_subset_card_eq hX
      exact ⟨A, Aᶜ, ⟨h2, .inl h1⟩, ⟨hc h2, .inr (subset_compl_comm.mp (h1.trans hXY))⟩,
        disjoint_compl_right⟩
  rcases le_total #Y d with hY | hY
  · exact key h hY
  · have : #X + #Y ≤ 2 * d := by
      rw [← card_union_of_disjoint h, ← hd]
      exact card_le_univ _
    obtain ⟨A, B, h1, h2, h3⟩ := key h.symm (by omega)
    exact ⟨B, A, h2, h1, h3.symm⟩

/-- Disjoint halves for at most two disjoint sets. -/
theorem exists_nearest_family [Nonempty V] {ι : Type*} {d : ℕ} (hd : Fintype.card V = 2 * d)
    (J : Finset ι) (X : ι → Finset V) (hX : ∀ j ∈ J, 1 / 3 < share (X j))
    (disj : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (X j) (X k)) :
    ∃ A : ι → Finset V, (∀ j ∈ J, Nearest d (X j) (A j)) ∧
      ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (A j) (A k) := by
  have hJ : #J ≤ 2 := by
    by_contra! h
    have h1 : ∑ j ∈ J, #(X j) ≤ Fintype.card V := by
      rw [← card_biUnion disj]
      exact card_le_univ _
    have h2 : ∑ j ∈ J, share (X j) ≤ 1 := by
      simp only [share_eq, ← sum_div]
      exact div_le_one_of_le₀ (by exact_mod_cast h1) (Nat.cast_nonneg _)
    have h3 : #J • (1 / 3 : ℝ) < ∑ j ∈ J, share (X j) := by
      rw [← sum_const]
      exact sum_lt_sum_of_nonempty (card_pos.mp (by omega)) hX
    have h4 : (3 : ℝ) ≤ #J := by exact_mod_cast h
    rw [nsmul_eq_mul] at h3
    linarith
  rcases (by omega : #J = 0 ∨ #J = 1 ∨ #J = 2) with h | h | h
  · rw [card_eq_zero.mp h]
    exact ⟨X, by simp, by simp⟩
  · obtain ⟨j, rfl⟩ := card_eq_one.mp h
    obtain ⟨A, hA⟩ := exists_nearest hd (X j)
    refine ⟨fun _ => A, by simpa using hA, fun i hi k hk h => ?_⟩
    exact absurd ((mem_singleton.mp hi).trans (mem_singleton.mp hk).symm) h
  · obtain ⟨j, k, hjk, rfl⟩ := card_eq_two.mp h
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_nearest_pair hd
      (disj j (by simp) k (by simp) hjk)
    refine ⟨fun i => if i = j then A else B, ?_, ?_⟩
    · intro i hi
      obtain rfl | rfl : i = j ∨ i = k := by simpa using hi
      · simpa using hA
      · simpa [hjk.symm] using hB
    · intro i hi l hl hil
      obtain rfl | rfl : i = j ∨ i = k := by simpa using hi
      · obtain rfl | rfl : l = i ∨ l = k := by simpa using hl
        · exact absurd rfl hil
        · simpa [hjk.symm] using hAB
      · obtain rfl | rfl : l = j ∨ l = i := by simpa using hl
        · simpa [hjk.symm] using hAB.symm
        · exact absurd rfl hil

variable [Fintype R]

theorem defect_nonneg (Q : Sys R V) (i j : R) : 0 ≤ defect Q.c i j := by
  have h : ∀ i j a, part Q.c i j a ≤ 1 / 2 := fun i j a =>
    (single_le_sum (f := fun j => part Q.c i j a) (fun k _ => Q.part_nonneg i k a)
      (mem_univ j)).trans (Q.load_le i a)
  refine expect_nonneg fun a _ => expect_nonneg fun b _ => ?_
  have h1 := h i j a
  have h2 := h j i b
  have h3 := Q.part_nonneg i j a
  have h4 := Q.part_nonneg j i b
  have h5 : part Q.c i j a * part Q.c j i b ≤ 1 / 4 := by nlinarith
  have h6 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  exact add_nonneg (mul_nonneg (Q.nonneg _ _ _ _) (by linarith))
    (mul_nonneg (sub_nonneg.mpr (Q.le_one _ _ _ _)) (mul_nonneg h3 h4))

/-- Every system is close to a system of links between halves. -/
theorem exists_halves [Nonempty V] {d : ℕ} (hd : Fintype.card V = 2 * d) (Q : Sys R V) :
    ∃ H : Halves R V, distance Q.c H.c ≤ 42 * ((∑ i, ∑ j, defect Q.c i j) / 2) := by
  have hle : ∀ i j a, part Q.c i j a ≤ 1 / 2 := fun i j a =>
    (single_le_sum (f := fun j => part Q.c i j a) (fun k _ => Q.part_nonneg i k a)
      (mem_univ j)).trans (Q.load_le i a)
  let X : R → R → Finset V := fun i j => heavy (part Q.c i j)
  let strong : R → R → Prop := fun i j => 1 / 3 < share (X i j) ∧ 1 / 3 < share (X j i)
  have disj : ∀ i j k, j ≠ k → Disjoint (X i j) (X i k) := by
    intro i j k h
    rw [disjoint_left]
    intro a h1 h2
    simp only [X, heavy, mem_filter, mem_univ, true_and] at h1 h2
    have := Q.sum_part_le i a {j, k}
    rw [sum_pair h] at this
    linarith
  choose A hA hAd using fun i => exists_nearest_family hd (univ.filter (strong i)) (X i)
    (fun j hj => (mem_filter.mp hj).2.1) fun j _ k _ h => disj i j k h
  let H : Halves R V :=
    { link := strong
      half := A
      link_symm := fun i j h => ⟨h.2, h.1⟩
      irrefl := fun i h => by
        have e : X i i = ∅ := by
          ext a
          simp only [X, heavy, mem_filter, mem_univ, true_and, notMem_empty, iff_false, part,
            Q.diag, expect_const_zero]
          norm_num
        have h1 := h.1
        rw [e] at h1
        norm_num [share, ind] at h1
      card_half := fun i j h => by rw [(hA i j (by simpa using h)).1, hd]
      disj := fun i j k h1 h2 h => hAd i j (by simpa using h1) k (by simpa using h2) h }
  refine ⟨H, ?_⟩
  suffices h : ∀ i j, 𝔼 a, 𝔼 b, |H.c i j a b - Q.c i j a b| ≤ 42 * defect Q.c i j by
    rw [distance, mul_div_assoc', mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) zero_le_two
    rw [mul_sum]
    exact sum_le_sum fun j _ => h i j
  intro i j
  obtain ⟨T, h1, h2, h3, h4⟩ := link_bounds (c := Q.c i j) (r := part Q.c i j) (t := part Q.c j i)
    (Q.nonneg i j) (Q.le_one i j) (fun a => rfl)
    (fun b => expect_congr rfl fun a _ => Q.symm i j a b) (hle i j) (hle j i)
  change T ≤ 12 * defect Q.c i j at h1
  change share (X i j) * |share (X j i) - 1 / 2| ≤ T at h3
  change share (X j i) * |share (X i j) - 1 / 2| ≤ T at h4
  have hX0 := share_nonneg (X i j)
  have hY0 := share_nonneg (X j i)
  have hX1 := share_le_one (X i j)
  have hY1 := share_le_one (X j i)
  have hD := defect_nonneg Q i j
  by_cases hs : strong i j
  · have a1 := (hA i j (by simpa using hs)).expect_abs hd
    have a2 := (hA j i (by simpa [strong] using hs.symm)).expect_abs hd
    have hsh : share (A i j) = 1 / 2 := H.share_half hs
    have e : ∀ a b, H.c i j a b = ind (A i j) a * ind (A j i) b := fun a b => ite_eq_left hs
    have hY : 1 / 3 * |share (X j i) - 1 / 2| ≤ T :=
      (mul_le_mul_of_nonneg_right hs.1.le (abs_nonneg _)).trans h3
    calc _ ≤ 𝔼 a, 𝔼 b, (|Q.c i j a b - ind (X i j) a * ind (X j i) b| +
          |ind (X i j) a - ind (A i j) a| * ind (X j i) b +
          ind (A i j) a * |ind (X j i) b - ind (A j i) b|) := by
          refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
          rw [e]
          have e1 : ind (A i j) a * ind (A j i) b - Q.c i j a b =
              -(Q.c i j a b - ind (X i j) a * ind (X j i) b) +
                -((ind (X i j) a - ind (A i j) a) * ind (X j i) b) +
                -(ind (A i j) a * (ind (X j i) b - ind (A j i) b)) := by ring
          rw [e1]
          refine (abs_add_three _ _ _).trans (le_of_eq ?_)
          rw [abs_neg, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _ b),
            abs_of_nonneg (ind_nonneg (A i j) a)]
      _ = (𝔼 a, 𝔼 b, |Q.c i j a b - ind (X i j) a * ind (X j i) b|) +
          |share (X i j) - 1 / 2| * share (X j i) + share (A i j) * |share (X j i) - 1 / 2| := by
          simp only [expect_add_distrib, ← mul_expect, ← expect_mul, a1, a2]
          rfl
      _ ≤ _ := by
          rw [hsh]
          linarith [h2]
  · have e : ∀ a b, |H.c i j a b - Q.c i j a b| = Q.c i j a b := fun a b => by
      rw [show H.c i j a b = 0 from ite_eq_right hs, zero_sub, abs_neg,
        abs_of_nonneg (Q.nonneg i j a b)]
    have hprod : share (X i j) * share (X j i) ≤ 2 * T := by
      have hT : 0 ≤ T := (mul_nonneg hX0 (abs_nonneg _)).trans h3
      rcases not_and_or.mp hs with h | h
      · have h := not_lt.mp h
        have h5 : 1 / 6 ≤ |share (X i j) - 1 / 2| := by
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        have := mul_le_mul_of_nonneg_left h5 hY0
        nlinarith
      · have h := not_lt.mp h
        have h5 : 1 / 6 ≤ |share (X j i) - 1 / 2| := by
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        have := mul_le_mul_of_nonneg_left h5 hX0
        nlinarith
    simp only [e]
    calc _ ≤ 𝔼 a, 𝔼 b, (|Q.c i j a b - ind (X i j) a * ind (X j i) b| +
          ind (X i j) a * ind (X j i) b) :=
          expect_le_expect fun a _ => expect_le_expect fun b _ => by
            linarith [le_abs_self (Q.c i j a b - ind (X i j) a * ind (X j i) b)]
      _ = (𝔼 a, 𝔼 b, |Q.c i j a b - ind (X i j) a * ind (X j i) b|) +
          share (X i j) * share (X j i) := by
          simp only [expect_add_distrib, ← mul_expect, ← expect_mul]
          rfl
      _ ≤ _ := by linarith [h2]

end SoftConflicts
