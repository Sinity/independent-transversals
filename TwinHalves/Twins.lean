module

public import TwinHalves.Split
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import DenseLinks.Forest
import TwinHalves.Deletion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Rows with a twin half

A set `A` of labels is a twin half of its row if it has mass `1/2` and all its labels have the same
neighbours. A row with a twin half can be deleted, and twin halves of other rows stay twin halves,
as long as no two of them are completely joined. Dense links between other rows survive as well.
-/

@[expose] public section

namespace DenseLinks.MeasuredGraph

open Finset

universe u

variable {R : Type*} {V : Type u} [Fintype R] [Fintype V] {G : MeasuredGraph R V} {M : R}
  {A : Set V}

/-- The labels in `A` have half the mass of their row, and they have the same neighbours. -/
structure IsTwinHalf (G : MeasuredGraph R V) (r : R) (A : Set V) : Prop where
  half : ∑ m, G.inner r A m = 1
  twin : ∀ v ∈ A, ∀ w ∈ A, ∀ s x, G.adj r v s x → G.adj r w s x

/-- All neighbours of a label near a twin half lie in this half. -/
theorem IsTwinHalf.nbrMass_eq (h : G.IsTwinHalf M A) {r : R} {v : V} (hn : G.Near M A r v)
    (hv : 0 < G.mass r v) :
    (∀ s, s ≠ M → G.nbrMass r v s = 0) ∧ ∀ m ∉ A, 0 < G.mass M m → ¬ G.adj M m r v := by
  classical
  obtain ⟨m₀, hm₀, -, hadj⟩ := hn
  have hA : ∀ m ∈ A, G.adj r v M m := fun m hm ↦ G.symm (h.twin m₀ hm₀ m hm r v hadj)
  have hle : ∀ m, G.inner M A m / 2 ≤ G.mass M m * (if G.adj r v M m then 1 else 0) := by
    intro m
    have h0 := G.mass_nonneg M m
    by_cases hm : m ∈ A
    · rw [inner, ite_eq_left hm, ite_eq_left (hA m hm)]; linarith
    · rw [inner, ite_eq_right hm, mul_zero, zero_div]; split_ifs <;> linarith
  have hhalf : ∑ m, G.inner M A m / 2 = 1 / 2 := by rw [← sum_div, h.half]
  have hM : 1 / 2 ≤ G.nbrMass r v M := by
    rw [← hhalf, nbrMass]; exact sum_le_sum fun m _ ↦ hle m
  have hall : ∑ s, G.nbrMass r v s ≤ 1 / 2 := G.sum_nbr_le r v hv
  constructor
  · intro s hs
    have h1 : G.nbrMass r v M + G.nbrMass r v s ≤ ∑ s, G.nbrMass r v s := by
      rw [← sum_pair hs.symm]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ ↦ G.nbrMass_nonneg r v t
    linarith [G.nbrMass_nonneg r v s]
  · intro m hm hpos hmv
    have h1 : G.nbrMass r v M ≤ 1 / 2 :=
      (single_le_sum (fun s _ ↦ G.nbrMass_nonneg r v s) (mem_univ M)).trans hall
    refine absurd h1 (not_le.mpr ?_)
    rw [← hhalf, nbrMass]
    refine sum_lt_sum (fun m _ ↦ hle m) ⟨m, mem_univ m, ?_⟩
    rw [inner, ite_eq_right hm, mul_zero, zero_div, ite_eq_left (G.symm hmv), mul_one]
    exact hpos

/-- A row with a twin half can be deleted. -/
theorem IsTwinHalf.isRemovable (h : G.IsTwinHalf M A) : G.IsRemovable M A := by
  classical
  refine ⟨h.half, ?_, fun hn hv hm hpos ↦ (h.nbrMass_eq hn hv).2 _ hm hpos,
    fun {r v m} hn hv hm hpos ↦ ?_⟩
  · by_cases hex : ∃ m ∈ A, 0 < G.mass M m
    · obtain ⟨m, hm, hpos⟩ := hex
      refine le_trans (sum_le_sum fun r _ ↦ sum_le_sum fun v _ ↦ ?_) (G.sum_nbr_le M m hpos)
      refine mul_le_mul_of_nonneg_left ?_ (G.mass_nonneg r v)
      by_cases hn : G.Near M A r v
      · obtain ⟨m₀, hm₀, -, hadj⟩ := hn
        rw [ite_eq_left (h.twin m₀ hm₀ m hm r v hadj)]; split_ifs <;> norm_num
      · rw [ite_eq_right hn]; split_ifs <;> norm_num
    · refine (sum_eq_zero fun r _ ↦ sum_eq_zero fun v _ ↦ ?_).trans_le (by norm_num)
      rw [ite_eq_right fun ⟨m, hm, hpos, _⟩ ↦ hex ⟨m, hm, hpos⟩, mul_zero]
  · calc _ ≤ ∑ s, ((if s = M then 0 else G.nbrMass r v s) + G.nbrMass M m s) := by
          refine sum_le_sum fun s _ ↦ ?_
          split_ifs with hs
          · rw [zero_add]; exact G.nbrMass_nonneg _ _ _
          rw [nbrMass, nbrMass, ← sum_add_distrib]
          refine sum_le_sum fun w _ ↦ ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (G.mass_nonneg s w)
          by_cases h1 : G.adj r v s w
          · rw [ite_eq_left (.inl h1), ite_eq_left h1]; split_ifs <;> norm_num
          · by_cases h2 : G.adj M m s w
            · rw [ite_eq_left h2]; split_ifs <;> norm_num
            · rw [ite_eq_right fun h ↦ h.elim h1 fun h ↦ h2 h.2]; split_ifs; norm_num
      _ = ∑ s, G.nbrMass M m s := by
          refine sum_congr rfl fun s _ ↦ ?_
          split_ifs with hs
          · rw [zero_add]
          · rw [(h.nbrMass_eq hn hv).1 s hs, zero_add]
      _ ≤ 1 / 2 := G.sum_nbr_le M m hpos

section Survival

variable (h : G.IsRemovable M A)

theorem Linked.of_split {r s : R} (hl : (G.split h).Linked r s) :
    r ≠ M ∧ s ≠ M ∧ (G.Linked r s ∨ G.Linked M r) := by
  obtain ⟨a, b, ha, hb, -, hr, hs, hab⟩ := hl
  obtain ⟨ha1, ha2, -⟩ := mass_pos_of_splitMass_pos ha
  obtain ⟨hb1, hb2, -⟩ := mass_pos_of_splitMass_pos hb
  refine ⟨hr, hs, ?_⟩
  rcases hab with hab | ⟨⟨m, -, hm, hadj⟩, -⟩ | ⟨-, hab⟩
  exacts [.inl ⟨_, _, ha1, hb1, hab⟩, .inr ⟨m, _, hm, ha1, hadj⟩, .inr ⟨_, _, hb2, ha1, hab⟩]

theorem nbrMass_le_split {r s : R} (hr : r ≠ M) (hs : s ≠ M) (hrs : r ≠ s) (a : V × V) :
    G.nbrMass r a.2 s ≤ (G.split h).nbrMass r a s := by
  classical
  rw [nbrMass, ← sum_splitMass_snd h.half s fun w ↦ if G.adj r a.2 s w then (1 : ℝ) else 0]
  refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (splitMass_nonneg s b)
  by_cases hab : G.adj r a.2 s b.2
  · rw [ite_eq_left hab, ite_eq_left (show (G.split h).adj r a s b from
      ⟨hrs, hr, hs, .inl hab⟩)]
  · rw [ite_eq_right hab]; split_ifs <;> norm_num

theorem Dense.split {r s : R} (hr : r ≠ M) (hs : s ≠ M) (hrs : r ≠ s) (hd : G.Dense r s) :
    (G.split h).Dense r s := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hd
  exact ⟨x, y, hxy,
    fun a ha ↦ (hx _ (mass_pos_of_splitMass_pos ha).1).trans (nbrMass_le_split h hr hs hrs a),
    fun b hb ↦ (hy _ (mass_pos_of_splitMass_pos hb).1).trans
      (nbrMass_le_split h hs hr hrs.symm b)⟩

end Survival

/-- Some label of `A` in row `r` is not adjacent to some label of `B` in row `s`. -/
def Apart (G : MeasuredGraph R V) (r : R) (A : Set V) (s : R) (B : Set V) : Prop :=
  ∃ v ∈ A, ∃ w ∈ B, ¬ G.adj r v s w

theorem Apart.symm {r s : R} {B : Set V} : G.Apart r A s B → G.Apart s B r A :=
  fun ⟨v, hv, w, hw, h⟩ ↦ ⟨w, hw, v, hv, fun h' ↦ h (G.symm h')⟩

/-- No label of a twin half is near another one. -/
theorem Apart.not_near {r : R} {B : Set V} (h : G.Apart M A r B) (hA : G.IsTwinHalf M A)
    (hB : G.IsTwinHalf r B) {v : V} (hv : v ∈ B) : ¬ G.Near M A r v := by
  rintro ⟨m, hm, -, hadj⟩
  obtain ⟨m', hm', w, hw, hne⟩ := h
  exact hne (hA.twin m hm m' hm' r w (G.symm (hB.twin v hv w hw M m (G.symm hadj))))

/-- Other twin halves survive the deletion of a row. -/
theorem IsTwinHalf.split (hA : G.IsTwinHalf M A) {r : R} {B : Set V} (hB : G.IsTwinHalf r B)
    (hAB : G.Apart M A r B) :
    (G.split hA.isRemovable).IsTwinHalf r {a | a.2 ∈ B} where
  half := by
    classical
    exact (sum_splitMass_snd hA.half r fun v ↦ if v ∈ B then (2 : ℝ) else 0).trans hB.half
  twin := by
    rintro a ha b hb s x ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with h4 | h4 | h4
    exacts [.inl (hB.twin _ ha _ hb _ _ h4), absurd h4.1 (hAB.not_near hA hB ha),
      .inr (.inr ⟨h4.1, G.symm (hB.twin _ ha _ hb _ _ (G.symm h4.2))⟩)]

theorem Apart.split (hA : G.IsTwinHalf M A) {r s : R} {B C : Set V} (hB : G.IsTwinHalf r B)
    (hC : G.IsTwinHalf s C) (hAB : G.Apart M A r B) (hAC : G.Apart M A s C)
    (hBC : G.Apart r B s C) :
    (G.split hA.isRemovable).Apart r {a | a.2 ∈ B} s {a | a.2 ∈ C} := by
  obtain ⟨v, hv, w, hw, h⟩ := hBC
  refine ⟨(v, v), hv, (v, w), hw, fun ⟨_, _, _, h'⟩ ↦ ?_⟩
  rcases h' with h' | h' | h'
  exacts [h h', hAB.not_near hA hB hv h'.1, hAC.not_near hA hC hw h'.1]

variable [DecidableEq R]

/-- **Rows with a twin half.** Let every row of `J` have a designated twin half, such that no two
of these halves are completely joined, and let the other rows with links lie in `K`. If the rows of
`K` can be coloured with two colours such that rows of the same colour are joined by chains of
dense links within the colour, then the weighted count is at least `2⁻ⁿ` times the product of the
geometric means, where `n + 1` is the number of rows in `J` and `K`. -/
theorem goodUpTo_of_twins (κ : R → Bool) (K : Finset R) (J : Finset R) :
    ∀ (V : Type u) [Fintype V] (G : MeasuredGraph R V) (A : R → Set V), Disjoint J K →
      (∀ r ∈ J, G.IsTwinHalf r (A r)) →
      (∀ r ∈ J, ∀ s ∈ J, r ≠ s → G.Apart r (A r) s (A s)) →
      (∀ r s, G.Linked r s → r ∈ J ∨ r ∈ K) →
      (∀ r ∈ K, ∀ s ∈ K, κ r = κ s → Relation.ReflTransGen
        (fun a b ↦ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ κ a = κ b ∧ G.Dense a b) r s) →
      G.GoodUpTo (#K - 1 + #J) := by
  induction J using Finset.induction_on with
  | empty =>
    intro V _ G A _ _ _ hlink hchain
    have hT : (⊤ : SimpleGraph Bool).IsAcyclic := by
      intro v c hc
      have h1 := hc.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_bool] at h1
      have := hc.three_le_length
      lia
    refine (hasLaw_of_forest_on hT κ G K
      (fun r s h ↦ (hlink r s h).resolve_left (notMem_empty r))
      (fun _ _ _ h ↦ h) hchain).goodUpTo
  | insert M J hM ih =>
    intro V _ G A hdisj htwin hapart hlink hchain
    have hMA := htwin M (mem_insert_self M J)
    have hJ : ∀ r ∈ J, G.IsTwinHalf r (A r) := fun r hr ↦ htwin r (mem_insert_of_mem hr)
    have hMJ : ∀ r ∈ J, G.Apart M (A M) r (A r) := fun r hr ↦
      hapart M (mem_insert_self M J) r (mem_insert_of_mem hr) fun h ↦ hM (h ▸ hr)
    have hMK : M ∉ K := disjoint_left.mp hdisj (mem_insert_self M J)
    rw [card_insert_of_notMem hM, ← add_assoc]
    refine GoodUpTo.of_split hMA.isRemovable (ih _ _ (fun r ↦ {a | a.2 ∈ A r})
      (disjoint_of_subset_left (subset_insert M J) hdisj)
      (fun r hr ↦ hMA.split (hJ r hr) (hMJ r hr))
      (fun r hr s hs hrs ↦ Apart.split hMA (hJ r hr) (hJ s hs) (hMJ r hr) (hMJ s hs)
        (hapart r (mem_insert_of_mem hr) s (mem_insert_of_mem hs) hrs)) (fun r s h ↦ ?_)
      fun r hr s hs hrs ↦ ?_)
    · obtain ⟨hrM, -, hl⟩ := h.of_split
      have : r ∈ insert M J ∨ r ∈ K := by
        rcases hl with hl | hl
        exacts [hlink r s hl, hlink r M hl.symm]
      exact this.imp_left fun h ↦ mem_of_mem_insert_of_ne h hrM
    · refine Relation.ReflTransGen.mono (fun a b ⟨ha, hb, hab, hκ, hd⟩ ↦ ⟨ha, hb, hab, hκ, ?_⟩)
        _ _ (hchain r hr s hs hrs)
      exact hd.split _ (fun h ↦ hMK (h ▸ ha)) (fun h ↦ hMK (h ▸ hb)) hab

end DenseLinks.MeasuredGraph
