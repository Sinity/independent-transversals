module

public import ClearSets.ManyClear.Main
import ClearSets.ManyClear.End
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# When is the mean number of clear rows half the number of rows?

`excess_eq_zero_iff`: exactly for the unions of rings and full pairs. Every label then has all its
conflicts in one row, its target. If the labels of a row have two targets, the row is in a ring. If
they have one target, the two rows are a full pair.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}
  {σ : Equiv.Perm I} {A : I → Set V} {r : I → V → I}

/-- A union of rings and full pairs. The rows `i` with `σ (σ i) = i` are in pairs, and the others
are in rings. -/
structure RingsAndPairs (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (σ : Equiv.Perm I)
    (A : I → Set V) : Prop where
  ne : ∀ i, σ i ≠ i
  half : ∀ i, σ (σ i) ≠ i → (∑ v, if v ∈ A i then μ i v else 0) = 1 / 2
  adj : ∀ i u k v, σ (σ i) ≠ i → 0 < μ i u → 0 < μ k v →
    (G.Adj (i, u) (k, v) ↔ (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i))
  pair : ∀ i u, σ (σ i) = i → 0 < μ i u → load μ G (i, u) (σ i) = 1 / 2

/-! ### The mean of such a union -/

omit [Fintype I] in
lemma sum_compl (h : Law μ) (i : I) (half : (∑ v, if v ∈ A i then μ i v else 0) = 1 / 2)
    {B : Set V} (hB : B = (A i)ᶜ) : (∑ v, if v ∈ B then μ i v else 0) = 1 / 2 :=
  (sum_congr rfl fun v _ ↦ if_congr (by rw [hB, Set.mem_compl_iff]) rfl rfl).trans
    (sum_not_mem h i half)

lemma prod_eq_half {c : I → ℝ} (h0 : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i ≤ 1 / 2) {k : I}
    (hk : c k = 1 / 2) : ∏ i, (1 - c i) = 1 / 2 := by
  rw [← add_sum_erase _ _ (mem_univ k), hk] at h1
  have h2 : ∑ i ∈ univ.erase k, c i = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun i _ ↦ h0 i)
  have h3 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ h0 i).mp h2
  rw [← mul_prod_erase _ _ (mem_univ k), hk, prod_eq_one fun i hi ↦ by rw [h3 i hi, sub_zero]]
  norm_num

lemma RingsAndPairs.exists_load (h : System μ G) (hR : RingsAndPairs μ G σ A) {i : I} {u : V}
    (hu : 0 < μ i u) : ∃ k, load μ G (i, u) k = 1 / 2 := by
  by_cases hi : σ (σ i) = i
  · exact ⟨σ i, hR.pair i u hi hu⟩
  have congr {k : I} {B : Set V} (hB : ∀ v, 0 < μ k v → (G.Adj (i, u) (k, v) ↔ v ∈ B)) :
      load μ G (i, u) k = ∑ v, if v ∈ B then μ k v else 0 := by
    refine sum_congr rfl fun v _ ↦ ?_
    rcases (h.nonneg k v).eq_or_lt with hv | hv
    · simp [← hv]
    · exact if_congr (hB v hv) rfl rfl
  by_cases hA : u ∈ A i
  · obtain ⟨k, rfl⟩ := σ.surjective i
    have hk : σ (σ k) ≠ k := fun h1 ↦ hi (congrArg σ h1)
    refine ⟨k, ?_⟩
    rw [congr (B := (A k)ᶜ) fun v hv ↦ ?_]
    · exact sum_compl h.law k (hR.half k hk) rfl
    · rw [hR.adj _ _ _ _ hi hu hv, Set.mem_compl_iff]
      have := hk.symm
      tauto
  · have hk : σ (σ (σ i)) ≠ σ i := fun h1 ↦ hi (σ.injective h1)
    refine ⟨σ i, ?_⟩
    rw [congr (B := A (σ i)) fun v hv ↦ ?_]
    · exact hR.half _ hk
    · rw [hR.adj _ _ _ _ hi hu hv]
      tauto

theorem RingsAndPairs.excess_eq (h : System μ G) (hR : RingsAndPairs μ G σ A) :
    excess μ G = 0 := by
  refine sum_eq_zero fun i _ ↦ sub_eq_zero.mpr ?_
  calc free μ G i = ∑ u, μ i u * (1 / 2) := sum_congr rfl fun u _ ↦ by
        rcases (h.nonneg i u).eq_or_lt with hu | hu
        · simp [← hu]
        obtain ⟨k, hk⟩ := hR.exists_load h hu
        rw [prod_eq_half (load_nonneg h.law (i, u)) (h.sum_load _) hk]
    _ = 1 / 2 := by rw [← sum_mul, h.sum_one, one_mul]

/-! ### Rows with one target -/

/-- If more than half of the labels of a row have the target `k`, then all have it. -/
lemma Target.only (h : System μ G) (hr : Target μ G r) {i k : I} (hik : 1 / 2 < towards μ r i k)
    {l : I} (hl : towards μ r i l ≠ 0) : l = k := by
  by_contra h1
  have h2 := hr.half_le h hl
  have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ {k, l})
    fun j _ _ ↦ towards_nonneg (r := r) h i j
  rw [sum_pair (Ne.symm h1), sum_towards h] at h3
  linarith

lemma towards_ne_zero (h : System μ G) {i : I} {u : V} (hu : 0 < μ i u) :
    towards μ r i (r i u) ≠ 0 := (hu.trans_le (le_towards h i u)).ne'

/-- The rings have at least three rows, if no row has only one target. -/
lemma Rings.no_pair (h : System μ G) (hr : Target μ G r) (hw : ∀ i k, towards μ r i k ≤ 1 / 2)
    (hR : Rings μ G σ A) (i : I) : σ (σ i) ≠ i := by
  intro hi
  have pos {k : I} {B : Set V} (hB : (∑ v, if v ∈ B then μ k v else 0) = 1 / 2) :
      ∃ v ∈ B, 0 < μ k v := by
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ v, if v ∈ B then μ k v else 0) ≠ 0 by rw [hB]; norm_num)
    by_cases h1 : v ∈ B
    · rw [ite_eq_left h1] at hv
      exact ⟨v, h1, (h.nonneg k v).lt_of_ne' hv⟩
    · exact absurd (ite_eq_right h1) hv
  have key (u : V) (hu : 0 < μ i u) : r i u = σ i := by
    by_cases hA : u ∈ A i
    · obtain ⟨v, hv, hv'⟩ := pos (B := (A (σ i))ᶜ) (sum_compl h.law _ (hR.half (σ i)) rfl)
      exact hr.row_eq h hu hv' ((hR.adj _ _ _ _ hu hv').mpr (.inr ⟨hi.symm, hv, hA⟩))
    · obtain ⟨v, hv, hv'⟩ := pos (hR.half (σ i))
      exact hr.row_eq h hu hv' ((hR.adj _ _ _ _ hu hv').mpr (.inl ⟨rfl, hA, hv⟩))
  have h1 : towards μ r i (σ i) = 1 := by
    rw [← h.sum_one i]
    refine sum_congr rfl fun u _ ↦ ?_
    rcases (h.nonneg i u).eq_or_lt with hu | hu
    · simp [← hu]
    · exact ite_eq_left (key u hu)
  linarith [hw i (σ i)]

/-! ### The union of rings and pairs -/

theorem exists_rings_and_pairs (h : System μ G) (hX : excess μ G = 0) :
    ∃ σ A, RingsAndPairs μ G σ A := by
  obtain ⟨r, hr⟩ := exists_target h hX
  -- `J` has the rows whose labels have two targets.
  let P (i : I) : Prop := ∀ k, towards μ r i k ≤ 1 / 2
  let J := {i // P i}
  have closed {i : I} (hi : P i) {u : V} (hu : 0 < μ i u) : P (r i u) := by
    intro k
    by_contra h1
    have h2 : towards μ r (r i u) i ≠ 0 := by
      rw [hr.symm h]
      exact towards_ne_zero h hu
    obtain rfl := hr.only h (not_le.mp h1) h2
    rw [hr.symm h] at h1
    exact h1 (hi _)
  let μ' (i : J) (v : V) : ℝ := μ i.1 v
  let G' : SimpleGraph (J × V) := G.comap fun p ↦ (p.1.1, p.2)
  have h' : System μ' G' := by
    refine ⟨fun i v ↦ h.nonneg _ v, fun i ↦ h.sum_one _,
      fun p q hA h1 ↦ h.row_ne _ _ hA (congrArg Subtype.val h1), fun p ↦ ?_⟩
    refine le_trans ?_ (h.sum_load (p.1.1, p.2))
    have h1 := sum_subtype (p := P) (F := (inferInstance : Fintype J)) (univ.filter P)
      (fun i ↦ by simp) fun k ↦ load μ G (p.1.1, p.2) k
    exact h1.symm.le.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun k _ _ ↦ load_nonneg h.law _ k)
  let r' (i : J) (u : V) : J := if h1 : P (r i.1 u) then ⟨r i.1 u, h1⟩ else i
  have r'_eq (i : J) {u : V} (hu : 0 < μ i.1 u) : (r' i u).1 = r i.1 u :=
    congrArg Subtype.val (dite_eq_left (closed i.2 hu))
  have hr' : Target μ' G' r' := by
    refine ⟨fun i u hu ↦ ?_, fun i u hu l hl ↦ ?_⟩
    · change load μ G (i.1, u) (r' i u).1 = 1 / 2
      rw [r'_eq i hu]
      exact hr.eq i.1 u hu
    · exact hr.zero i.1 u hu l.1 fun h1 ↦ hl (Subtype.ext (h1.trans (r'_eq i hu).symm))
  have hw (i k : J) : towards μ' r' i k ≤ 1 / 2 := by
    refine le_trans (sum_le_sum fun u _ ↦ ?_) (i.2 k.1)
    rcases (h.nonneg i.1 u).eq_or_lt with hu | hu
    · simp [μ', ← hu]
    · have h1 : r' i u = k ↔ r i.1 u = k.1 := by rw [Subtype.ext_iff, r'_eq i hu]
      split_ifs with h2 h3 h3
      exacts [le_rfl, absurd (h1.mp h2) h3, absurd (h1.mpr h3) h2, le_rfl]
  obtain ⟨σ', A', hR⟩ := exists_rings h' hr' hw
  have hσ' := hR.no_pair h' hr' hw
  -- The partner of a row whose labels have one target.
  have h1 (i : I) (hi : ¬ P i) : ∃ k, 1 / 2 < towards μ r i k := by
    simpa only [P, not_forall, not_le] using hi
  choose! p hp using h1
  have pP {i : I} (hi : ¬ P i) : ¬ P (p i) := fun h2 ↦ (h2 i).not_gt (by
    rw [hr.symm h]
    exact hp i hi)
  have pp {i : I} (hi : ¬ P i) : p (p i) = i := by
    refine (hr.only h (hp _ (pP hi)) (l := i) ?_).symm
    rw [hr.symm h]
    linarith [hp i hi]
  let f (i : I) : I := if h1 : P i then (σ' ⟨i, h1⟩).1 else p i
  have f_ring (i : J) : f i.1 = (σ' i).1 := dite_eq_left i.2
  have f_pair {i : I} (hi : ¬ P i) : f i = p i := dite_eq_right hi
  have inj : Function.Injective f := by
    intro i k hik
    by_cases hi : P i <;> by_cases hk : P k
    · rw [f_ring ⟨i, hi⟩, f_ring ⟨k, hk⟩] at hik
      exact congrArg Subtype.val (σ'.injective (Subtype.ext hik))
    · rw [f_ring ⟨i, hi⟩, f_pair hk] at hik
      exact absurd (hik ▸ (σ' ⟨i, hi⟩).2) (pP hk)
    · rw [f_ring ⟨k, hk⟩, f_pair hi] at hik
      exact absurd (hik ▸ (σ' ⟨k, hk⟩).2) (pP hi)
    · rw [f_pair hi, f_pair hk] at hik
      rw [← pp hi, hik, pp hk]
  let σ : Equiv.Perm I := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have s_ring (i : J) : σ i.1 = (σ' i).1 := f_ring i
  have s_pair {i : I} (hi : ¬ P i) : σ i = p i := f_pair hi
  have ring_iff (i : I) : σ (σ i) ≠ i ↔ P i := by
    by_cases hi : P i
    · refine iff_of_true (fun h2 ↦ hσ' ⟨i, hi⟩ (Subtype.ext ?_)) hi
      rwa [s_ring ⟨i, hi⟩, s_ring] at h2
    · exact iff_of_false (fun h2 ↦ h2 (by rw [s_pair hi, s_pair (pP hi), pp hi])) hi
  have mem {i : J} {v : V} : v ∈ {v | ∃ h1 : P i.1, v ∈ A' ⟨i.1, h1⟩} ↔ v ∈ A' i :=
    ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨i.2, h2⟩⟩
  refine ⟨σ, fun i ↦ {v | ∃ h1 : P i, v ∈ A' ⟨i, h1⟩}, fun i h2 ↦ ?_, fun i hi ↦ ?_,
    fun i u k v hi hu hv ↦ ?_, fun i u hi hu ↦ ?_⟩
  · by_cases hi : P i
    · exact (ring_iff i).mpr hi (by rw [h2, h2])
    · have h3 := hp i hi
      rw [← s_pair hi, h2, hr.self h] at h3
      norm_num at h3
  · have hi := (ring_iff i).mp hi
    rw [← hR.half ⟨i, hi⟩]
    refine sum_congr rfl fun v _ ↦ ?_
    split_ifs with h2 h3 h3
    exacts [rfl, absurd (mem.mp h2) h3, absurd (mem.mpr h3) h2, rfl]
  · have hi := (ring_iff i).mp hi
    by_cases hk : P k
    · have h2 := hR.adj ⟨i, hi⟩ u ⟨k, hk⟩ v hu hv
      rw [← mem (i := ⟨i, hi⟩), ← mem (i := ⟨k, hk⟩), Subtype.ext_iff, Subtype.ext_iff,
        ← s_ring, ← s_ring] at h2
      exact h2
    · refine iff_of_false (fun hA ↦ hk (hr.row_eq h hu hv hA ▸ closed hi hu)) ?_
      rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact hk (s_ring ⟨i, hi⟩ ▸ (σ' ⟨i, hi⟩).2)
      · exact pP hk (s_pair hk ▸ hi)
  · have hi : ¬ P i := fun h2 ↦ (ring_iff i).mpr h2 hi
    rw [s_pair hi, ← hr.only h (hp i hi) (towards_ne_zero h hu)]
    exact hr.eq i u hu

/-- **The mean number of clear rows is half the number of rows** exactly for the unions of rings and
full pairs. -/
theorem excess_eq_zero_iff (h : System μ G) :
    excess μ G = 0 ↔ ∃ σ A, RingsAndPairs μ G σ A :=
  ⟨exists_rings_and_pairs h, fun ⟨_, _, hR⟩ ↦ hR.excess_eq h⟩

/-! ### Rows with different sets of labels -/

section

variable {V : I → Type*} [∀ i, Fintype (V i)] {μ : ∀ i, V i → ℝ} {G : SimpleGraph (Σ i, V i)}

lemma load_common (h0 : ∀ i v, 0 ≤ μ i v) {i k : I} (hik : i ≠ k) {u : V i} (hu : 0 < μ i u) :
    load (common μ) (commonGraph μ G) (i, ⟨i, u⟩) k =
      ∑ v, if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0 := by
  rw [load, ← sum_common k fun q ↦ if G.Adj ⟨i, u⟩ q then μ q.1 q.2 else 0]
  refine sum_congr rfl fun q _ ↦ ?_
  obtain ⟨k', v⟩ := q
  by_cases hk : k' = k
  · subst hk
    rw [common_self, ite_eq_left rfl]
    rcases (h0 k' v).eq_or_lt with hv | hv
    · simp [← hv]
    · exact if_congr (commonGraph_adj hu hv hik) rfl rfl
  · rw [common, ite_eq_right hk, ite_eq_right hk, ite_self]

theorem mean_eq_iff (h0 : ∀ i v, 0 ≤ μ i v) (h1 : ∀ i, ∑ v, μ i v = 1)
    (h2 : ∀ i u, 0 < μ i u →
      ∑ k ∈ univ.erase i, ∑ v, (if G.Adj ⟨i, u⟩ ⟨k, v⟩ then μ k v else 0) ≤ 1 / 2) :
    (∑ S ∈ powersetCard 1 univ,
        ∑ x : ∀ i, V i with ∀ i ∈ S, ∀ k, k ≠ i → ¬ G.Adj ⟨i, x i⟩ ⟨k, x k⟩, ∏ i, μ i (x i)) =
          (Fintype.card I : ℝ) / 2 ↔
      ∃ (σ : Equiv.Perm I) (A : ∀ i, Set (V i)), (∀ i, σ i ≠ i) ∧
        (∀ i, σ (σ i) ≠ i → ∑ v with v ∈ A i, μ i v = 1 / 2) ∧
        (∀ i u k v, i ≠ k → σ (σ i) ≠ i → 0 < μ i u → 0 < μ k v → (G.Adj ⟨i, u⟩ ⟨k, v⟩ ↔
          (k = σ i ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = σ k ∧ v ∉ A k ∧ u ∈ A i))) ∧
        ∀ i u, σ (σ i) = i → 0 < μ i u →
          ∑ v, (if G.Adj ⟨i, u⟩ ⟨σ i, v⟩ then μ (σ i) v else 0) = 1 / 2 := by
  have hS := system_common h0 h1 h2
  rw [← moment_common h0 1, moment_one hS, add_eq_left, excess_eq_zero_iff hS]
  constructor
  · rintro ⟨σ, A, hR⟩
    refine ⟨σ, fun i ↦ {v | ⟨i, v⟩ ∈ A i}, hR.ne, fun i hi ↦ ?_, fun i u k v hik hi hu hv ↦ ?_,
      fun i u hi hu ↦ ?_⟩
    · rw [← hR.half i hi, sum_half]
      rfl
    · rw [← commonGraph_adj hu hv hik]
      exact hR.adj i ⟨i, u⟩ k ⟨k, v⟩ hi (by rwa [common_self]) (by rwa [common_self])
    · rw [← load_common h0 (hR.ne i).symm hu]
      exact hR.pair i ⟨i, u⟩ hi (by rwa [common_self])
  · rintro ⟨σ, A, h3, h4, h5, h6⟩
    refine ⟨σ, fun _ ↦ {p | p.2 ∈ A p.1}, h3, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [sum_half, ← h4 i hi]
      rfl
    · rintro i ⟨i', u⟩ k ⟨k', v⟩ hi hu hv
      obtain rfl : i' = i := by_contra fun h7 ↦ hu.ne' (ite_eq_right h7)
      obtain rfl : k' = k := by_contra fun h7 ↦ hv.ne' (ite_eq_right h7)
      rw [common_self] at hu hv
      by_cases hik : i' = k'
      · subst hik
        have h7 := (h3 i').symm
        exact iff_of_false (fun hA ↦ hA.2.2.1 rfl) (by tauto)
      · rw [commonGraph_adj hu hv hik]
        exact h5 i' u k' v hik hi hu hv
    · rintro i ⟨i', u⟩ hi hu
      obtain rfl : i' = i := by_contra fun h7 ↦ hu.ne' (ite_eq_right h7)
      rw [common_self] at hu
      rw [load_common h0 (h3 i').symm hu]
      exact h6 i' u hi hu

end

end ClearSets
