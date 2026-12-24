module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Rows with links to at most two others

If every row has links to at most two other rows, the rows fall into rings and paths. A path is a ring
with a link of mass `0`. We prove this as an induction principle, with a longest path of rows.
-/

@[expose] public section

namespace TwoInequalities

open Finset Function
open scoped Classical

variable {R : Type*} {e : R → R → ℝ} {A : Finset R}

/-- Every row of `A` has links to at most two others, of total mass at most `2`. -/
structure Thin (e : R → R → ℝ) (A : Finset R) : Prop where
  symm : ∀ b c, e b c = e c b
  nonneg : ∀ b c, 0 ≤ e b c
  mass : ∀ b ∈ A, ∑ c ∈ A.erase b, e b c ≤ 2
  few : ∀ b ∈ A, #{c ∈ A.erase b | e b c ≠ 0} ≤ 2

theorem Thin.mono (h : Thin e A) (hB : B ⊆ A) : Thin e B where
  symm := h.symm
  nonneg := h.nonneg
  mass b hb := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase b hB)
    fun c _ _ ↦ h.nonneg b c).trans (h.mass b (hB hb))
  few b hb := (card_le_card (filter_subset_filter _ (erase_subset_erase b hB))).trans
    (h.few b (hB hb))

theorem Thin.eq_or_eq (h : Thin e A) {b c d x : R} (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hx : x ∈ A) (hcb : c ≠ b) (hdb : d ≠ b) (hxb : x ≠ b) (hcd : c ≠ d) (h1 : e b c ≠ 0)
    (h2 : e b d ≠ 0) (h3 : e b x ≠ 0) : x = c ∨ x = d := by
  by_contra! hne
  refine (h.few b hb).not_gt (two_lt_card.mpr ⟨c, ?_, d, ?_, x, ?_, hcd, hne.1.symm, hne.2.symm⟩)
  all_goals simp [*]

/-! ### A longest path of rows -/

/-- The rows `r 0, …, r k` of `A` are different, and each has a link to the next one. -/
structure IsPath (e : R → R → ℝ) (A : Finset R) (k : ℕ) (r : ℕ → R) : Prop where
  mem : ∀ i ≤ k, r i ∈ A
  inj : ∀ i ≤ k, ∀ j ≤ k, r i = r j → i = j
  link : ∀ i < k, e (r i) (r (i + 1)) ≠ 0

variable {k : ℕ} {r : ℕ → R}

theorem IsPath.reverse (symm : ∀ b c, e b c = e c b) (h : IsPath e A k r) :
    IsPath e A k fun i ↦ r (k - i) where
  mem i _ := h.mem _ (by lia)
  inj i hi j hj hij := by
    have := h.inj _ (by lia) _ (by lia) hij
    lia
  link i hi := by
    have h1 := h.link (k - (i + 1)) (by lia)
    rwa [show k - (i + 1) + 1 = k - i by lia, symm] at h1

theorem IsPath.extend (h : IsPath e A k r) {c : R} (hc : c ∈ A) (hne : ∀ i ≤ k, r i ≠ c)
    (hl : e (r k) c ≠ 0) : IsPath e A (k + 1) (update r (k + 1) c) where
  mem i hi := by
    rcases hi.eq_or_lt with rfl | hi
    · simpa
    · rw [update_of_ne hi.ne]
      exact h.mem i (by lia)
  inj i hi j hj hij := by
    rcases hi.eq_or_lt with rfl | hi <;> rcases hj.eq_or_lt with rfl | hj
    · rfl
    · rw [update_self, update_of_ne hj.ne] at hij
      exact absurd hij.symm (hne j (by lia))
    · rw [update_self, update_of_ne hi.ne] at hij
      exact absurd hij (hne i (by lia))
    · rw [update_of_ne hi.ne, update_of_ne hj.ne] at hij
      exact h.inj i (by lia) j (by lia) hij
  link i hi := by
    rw [update_of_ne hi.ne]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
    · rwa [update_self]
    · rw [update_of_ne (by lia)]
      exact h.link i hi'

theorem IsPath.lt_card (h : IsPath e A k r) : k < #A := by
  have h1 : #((range (k + 1)).image r) = k + 1 := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact h.inj i (by simpa [Nat.lt_succ_iff] using hi) j (by simpa [Nat.lt_succ_iff] using hj) hij
  have h2 : (range (k + 1)).image r ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact h.mem i (by simpa [Nat.lt_succ_iff] using hi)
  have := card_le_card h2
  lia

theorem exists_longest_path (hA : A.Nonempty) :
    ∃ k r, IsPath e A k r ∧ ∀ r', ¬ IsPath e A (k + 1) r' := by
  obtain ⟨b, hb⟩ := hA
  have h0 : ∃ r, IsPath e A 0 r := ⟨fun _ ↦ b, fun _ _ ↦ hb, by lia, by lia⟩
  by_contra! hno
  have h1 : ∀ k, ∃ r, IsPath e A k r := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact hno k ih.choose ih.choose_spec
  obtain ⟨r, hr⟩ := h1 #A
  exact hr.lt_card.false

/-- An inner row of the path has links only to the rows next to it. -/
theorem IsPath.inner (h : IsPath e A k r) (thin : Thin e A) {i : ℕ} (h0 : 0 < i) (hi : i < k)
    {c : R} (hc : c ∈ A) (hne : c ≠ r i) (hl : e (r i) c ≠ 0) : c = r (i - 1) ∨ c = r (i + 1) := by
  have h1 := h.link (i - 1) (by lia)
  rw [Nat.sub_add_cancel h0, thin.symm] at h1
  have ne : ∀ j ≤ k, ∀ l ≤ k, j ≠ l → r j ≠ r l := fun j hj l hl hjl e ↦ hjl (h.inj j hj l hl e)
  exact thin.eq_or_eq (h.mem i hi.le) (h.mem _ (by lia)) (h.mem _ hi) hc (ne _ (by lia) _ hi.le (by lia))
    (ne _ hi _ hi.le (by lia)) hne (ne _ (by lia) _ hi (by lia)) h1 (h.link i hi) hl

/-- No row outside a longest path has a link to it. -/
theorem IsPath.closed (h : IsPath e A k r) (thin : Thin e A) (hmax : ∀ r', ¬ IsPath e A (k + 1) r')
    {i : ℕ} (hi : i ≤ k) {c : R} (hc : c ∈ A) (hne : ∀ j ≤ k, r j ≠ c) : e (r i) c = 0 := by
  by_contra hl
  rcases hi.eq_or_lt with rfl | hi'
  · exact hmax _ (h.extend hc hne hl)
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact hmax _ ((h.reverse thin.symm).extend hc (fun j _ ↦ hne _ (by lia)) (by simpa using hl))
  rcases h.inner thin h0 hi' hc (hne i hi).symm hl with rfl | rfl
  exacts [hne _ (by lia) rfl, hne _ hi' rfl]

/-- The rows of a longest path: one row, two rows or a ring. -/
theorem IsPath.cases {P : Finset R → Prop} (h : IsPath e A k r) (thin : Thin e A)
    (one : ∀ b ∈ A, P {b}) (two : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → P {b, c})
    (ring : ∀ (n : ℕ) (r : ZMod (n + 3) → R), Injective r → univ.image r ⊆ A →
      (∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → e (r i) (r j) = 0) → P (univ.image r)) :
    P ((range (k + 1)).image r) := by
  have hsub : (range (k + 1)).image r ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact h.mem i (by simpa [Nat.lt_succ_iff] using hi)
  match k, h, hsub with
  | 0, h, _ => simpa using one _ (h.mem 0 le_rfl)
  | 1, h, _ =>
    have hne : r 0 ≠ r 1 := fun h1 ↦ absurd (h.inj 0 (by lia) 1 le_rfl h1) (by lia)
    have h1 : (range (1 + 1)).image r = {r 0, r 1} := by
      ext x
      simp [range_add_one, or_comm]
    rw [h1]
    exact two _ (h.mem 0 (by lia)) _ (h.mem 1 le_rfl) hne
  | n + 2, h, hsub =>
    let s : ZMod (n + 3) → R := fun i ↦ r i.val
    have hs : (range (n + 2 + 1)).image r = univ.image s := by
      ext x
      simp only [mem_image, mem_range, mem_univ, true_and, s]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by rw [ZMod.val_natCast_of_lt hi]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ZMod.val_lt i, rfl⟩
    have hval : ∀ i : ZMod (n + 3), i.val ≤ n + 2 := fun i ↦ Nat.lt_succ_iff.mp (ZMod.val_lt i)
    have hinj : Injective s := fun i j hij ↦
      ZMod.val_injective _ (h.inj _ (hval i) _ (hval j) hij)
    have cast_eq : ∀ (i : ZMod (n + 3)) (m : ℕ), i.val = m → i = m := fun i m him ↦ by
      rw [← him, ZMod.natCast_zmod_val]
    have hin : ∀ i j : ZMod (n + 3), i ≠ j → j ≠ i + 1 → i ≠ j + 1 → 0 < i.val → i.val < n + 2 →
        e (s i) (s j) = 0 := by
      intro i j hij h1 h2 h3 h4
      by_contra hl
      rcases h.inner thin h3 h4 (h.mem _ (hval j)) (hinj.ne hij.symm) hl with h5 | h5
      · have h6 := h.inj _ (hval j) _ (by lia) h5
        refine h2 ?_
        rw [cast_eq i (j.val + 1) (by lia)]
        push_cast
        rw [ZMod.natCast_zmod_val]
      · have h6 := h.inj _ (hval j) _ (by lia) h5
        refine h1 ?_
        rw [cast_eq j (i.val + 1) h6]
        push_cast
        rw [ZMod.natCast_zmod_val]
    rw [hs] at hsub ⊢
    refine ring n s hinj hsub fun i j hij h1 h2 ↦ ?_
    by_cases hi : 0 < i.val ∧ i.val < n + 2
    · exact hin i j hij h1 h2 hi.1 hi.2
    by_cases hj : 0 < j.val ∧ j.val < n + 2
    · rw [thin.symm]
      exact hin j i hij.symm h2 h1 hj.1 hj.2
    -- Both are ends of the path, so they are next to each other in the ring.
    exfalso
    have h0 : ((n + 2 : ℕ) : ZMod (n + 3)) + 1 = 0 := by
      have := ZMod.natCast_self (n + 3)
      push_cast at this ⊢
      linear_combination this
    have hi' : i.val = 0 ∨ i.val = n + 2 := by have := hval i; lia
    have hj' : j.val = 0 ∨ j.val = n + 2 := by have := hval j; lia
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hij (ZMod.val_injective _ (hi'.trans hj'.symm))
    · exact h2 (by rw [cast_eq i _ hi', cast_eq j _ hj', h0, Nat.cast_zero])
    · exact h1 (by rw [cast_eq i _ hi', cast_eq j _ hj', h0, Nat.cast_zero])
    · exact hij (ZMod.val_injective _ (hi'.trans hj'.symm))

/-- **Rows with links to at most two others** are unions of single rows, pairs and rings. A path of
rows is a ring in which one link has mass `0`. -/
theorem Thin.induction {P : Finset R → Prop} (h : Thin e A) (hA : A.Nonempty)
    (one : ∀ b ∈ A, P {b}) (two : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → P {b, c})
    (ring : ∀ (n : ℕ) (r : ZMod (n + 3) → R), Injective r → univ.image r ⊆ A →
      (∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → e (r i) (r j) = 0) → P (univ.image r))
    (union : ∀ B ⊆ A, ∀ C ⊆ A, Disjoint B C → (∀ b ∈ B, ∀ c ∈ C, e b c = 0) → P B → P C →
      P (B ∪ C)) : P A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain ⟨k, r, hr, hmax⟩ := exists_longest_path (e := e) hA
    set B := (range (k + 1)).image r
    have hsub : B ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hr.mem i (by simpa [Nat.lt_succ_iff] using hi)
    have hB : P B := hr.cases h one two ring
    obtain h0 | h0 := (A \ B).eq_empty_or_nonempty
    · rwa [Subset.antisymm (sdiff_eq_empty_iff_subset.mp h0) hsub]
    have h1 : r 0 ∈ B := mem_image_of_mem r (by simp)
    have h2 : #(A \ B) < #A := card_lt_card
      (ssubset_iff_of_subset sdiff_subset |>.mpr ⟨r 0, hsub h1, by simp [h1]⟩)
    have hC : A \ B ⊆ A := sdiff_subset
    have h3 := ih _ h2 (h.mono hC) h0 (fun b hb ↦ one b (hC hb))
      (fun b hb c hc ↦ two b (hC hb) c (hC hc)) (fun n r hr hr' ↦ ring n r hr (hr'.trans hC))
      (fun B hB C' hC' ↦ union B (hB.trans hC) C' (hC'.trans hC)) rfl
    rw [← union_sdiff_of_subset hsub]
    refine union B hsub _ hC disjoint_sdiff (fun b hb c hc ↦ ?_) hB h3
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    obtain ⟨hcA, hcB⟩ := mem_sdiff.mp hc
    refine hr.closed h hmax (by simpa [Nat.lt_succ_iff] using hi) hcA fun j hj hjc ↦ hcB ?_
    exact hjc ▸ mem_image_of_mem r (by simpa [Nat.lt_succ_iff] using hj)

end TwoInequalities
