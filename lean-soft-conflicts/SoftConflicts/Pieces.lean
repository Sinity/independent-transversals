module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Paths and rings of rows

In a graph with at most two neighbours at every vertex a longest path is a component: no edge leaves
it, and its only edges join consecutive vertices or the two ends. `exists_closed` is taken from
`RingLinks/Path.lean` of independent-transversals.

`Recursion link t f` says that the function `f` of sets of rows satisfies the recursion of the mean
weight for links between halves. Its values on a path and on a ring follow.
-/

open Finset
open scoped Classical
namespace SoftConflicts

variable {R : Type*} [Fintype R] {link : R → R → Prop}

theorem exists_closed (hs : ∀ r s, link r s → link s r) (hi : ∀ r, ¬link r r)
    (hd : ∀ r, (univ.filter (link r)).card ≤ 2) {A : Finset R} (hA : A.Nonempty) :
    ∃ (m : ℕ) (f : ℕ → R), 0 < m ∧ (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ i < m, f i ∈ A) ∧
      (∀ i, i + 1 < m → link (f i) (f (i + 1))) ∧
      ∀ i < m, ∀ s ∈ A, link (f i) s → ∃ j < m, s = f j ∧
        (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)) := by
  let P : ℕ → Prop := fun m => ∃ f : ℕ → R, 0 < m ∧ (∀ i < m, ∀ j < m, f i = f j → i = j) ∧
    (∀ i < m, f i ∈ A) ∧ ∀ i, i + 1 < m → link (f i) (f (i + 1))
  have hP1 : P 1 := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨fun _ => a, one_pos, fun i hi j hj _ => by omega, fun _ _ => ha, fun i hi => by omega⟩
  have hPc : ∀ m, P m → m ≤ A.card := by
    rintro m ⟨f, -, h1, h2, -⟩
    have := Finset.card_le_card_of_injOn (s := Finset.range m) f
      (fun i hi => h2 i (Finset.mem_range.mp hi))
      (fun i hi j hj e => h1 i (by simpa using hi) j (by simpa using hj) e)
    simpa using this
  obtain ⟨m, hm, hmax⟩ : ∃ m, P m ∧ ¬P (m + 1) := by
    refine ⟨Nat.findGreatest P A.card, Nat.findGreatest_spec (hPc 1 hP1) hP1, fun h => ?_⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hPc _ h) h
  obtain ⟨f, h0, h1, h2, h3⟩ := hm
  -- both ends are linked only to vertices of the path
  have hlast : ∀ s ∈ A, link (f (m - 1)) s → ∃ j < m, s = f j := by
    intro s hsA hl
    by_contra hc
    push Not at hc
    refine hmax ⟨fun i => if i < m then f i else s, by omega, ?_, ?_, ?_⟩
    · intro i hi' j hj e
      dsimp only at e
      split_ifs at e with a b b
      · exact h1 i a j b e
      · exact absurd e.symm (hc i a)
      · exact absurd e (hc j b)
      · omega
    · intro i _
      dsimp only
      split_ifs with a
      exacts [h2 i a, hsA]
    · intro i hi'
      dsimp only
      rw [ite_eq_left (by omega : i < m)]
      split_ifs with a
      · exact h3 i a
      · obtain rfl : i = m - 1 := by omega
        exact hl
  have hfirst : ∀ s ∈ A, link (f 0) s → ∃ j < m, s = f j := by
    intro s hsA hl
    by_contra hc
    push Not at hc
    refine hmax ⟨fun i => if i = 0 then s else f (i - 1), by omega, ?_, ?_, ?_⟩
    · intro i hi' j hj e
      dsimp only at e
      split_ifs at e with a b b
      · omega
      · exact absurd e (hc _ (by omega))
      · exact absurd e.symm (hc _ (by omega))
      · have := h1 _ (by omega) _ (by omega) e
        omega
    · intro i _
      dsimp only
      split_ifs with a
      exacts [hsA, h2 _ (by omega)]
    · intro i hi'
      dsimp only
      rw [ite_eq_right (by omega : ¬i + 1 = 0)]
      split_ifs with a
      · subst a
        exact hs _ _ hl
      · have := h3 (i - 1) (by omega)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
  have hmid : ∀ i, 0 < i → i + 1 < m → ∀ s, link (f i) s → s = f (i - 1) ∨ s = f (i + 1) := by
    intro i hi0 him s hl
    by_contra hc
    push Not at hc
    have a1 : link (f i) (f (i - 1)) := by
      have := h3 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact hs _ _ this
    have hne : f (i - 1) ≠ f (i + 1) := fun e => by
      have := h1 _ (by omega) _ (by omega) e
      omega
    have hsub : ({s, f (i - 1), f (i + 1)} : Finset R) ⊆ univ.filter (link (f i)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      exacts [hl, a1, h3 i him]
    have h3c := Finset.card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨_, _, _, hc.1, hc.2, hne, rfl⟩] at h3c
    have := hd (f i)
    omega
  -- a vertex of the path linked to an end is next to it or the other end
  have hback : ∀ i < m, ∀ j < m, link (f i) (f j) → 0 < j → j + 1 < m → i + 1 = j ∨ i = j + 1 := by
    intro i hi' j hj hl hj0 hjm
    rcases hmid j hj0 hjm _ (hs _ _ hl) with e | e
    · have := h1 _ hi' _ (by omega) e
      omega
    · exact Or.inr (h1 _ hi' _ (by omega) e)
  refine ⟨m, f, h0, h1, h2, h3, fun i him s hsA hl => ?_⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j < m, s = f j := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hfirst s hsA hl
    · rcases Nat.lt_or_ge (i + 1) m with h | h
      · rcases hmid i hi0 h s hl with e | e
        exacts [⟨_, by omega, e⟩, ⟨_, h, e⟩]
      · obtain rfl : i = m - 1 := by omega
        exact hlast s hsA hl
  refine ⟨j, hj, rfl, ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hi _ hl
  by_cases a : 0 < j ∧ j + 1 < m
  · have := hback i him j hj hl a.1 a.2
    omega
  · by_cases b : 0 < i ∧ i + 1 < m
    · have := hback j hj i him (hs _ _ hl) b.1 b.2
      omega
    · omega

/-- The places `i` and `j` of a path are next to each other. -/
def Next (i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1

/-- The places `i` and `j` of a ring of length `m` are next to each other. -/
def RingNext (m i j : ℕ) : Prop := Next i j ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)

/-- `g 0, …, g (m - 1)` are different, and `link` joins `g i` exactly to the `g j` with `N i j`. -/
structure Piece (link : R → R → Prop) (N : ℕ → ℕ → Prop) (m : ℕ) (g : ℕ → R) : Prop where
  pos : 0 < m
  inj : ∀ i < m, ∀ j < m, g i = g j → i = j
  iff : ∀ i < m, ∀ s, link (g i) s ↔ ∃ j < m, s = g j ∧ N i j

/-- A set closed under links contains a component that is a path or a ring. -/
theorem exists_piece (hs : ∀ r s, link r s → link s r) (hi : ∀ r, ¬link r r)
    (hd : ∀ r, #{s | link r s} ≤ 2) {A : Finset R} (hA : A.Nonempty)
    (hc : ∀ r ∈ A, ∀ s, link r s → s ∈ A) :
    ∃ (m : ℕ) (g : ℕ → R), (∀ i < m, g i ∈ A) ∧
      ((3 ≤ m ∧ Piece link (RingNext m) m g) ∨ Piece link Next m g) := by
  obtain ⟨m, g, h0, h1, h2, h3, h4⟩ := exists_closed hs hi hd hA
  have next : ∀ i < m, ∀ j < m, Next i j → link (g i) (g j) := by
    rintro i hi j hj (rfl | rfl)
    exacts [h3 i hj, hs _ _ (h3 j hi)]
  refine ⟨m, g, h2, ?_⟩
  by_cases h : 3 ≤ m ∧ link (g 0) (g (m - 1))
  · refine .inl ⟨h.1, h0, h1, fun i hi s => ⟨fun hl => ?_, ?_⟩⟩
    · obtain ⟨j, hj, e, h5⟩ := h4 i hi s (hc _ (h2 i hi) s hl) hl
      exact ⟨j, hj, e, by unfold RingNext Next; omega⟩
    · rintro ⟨j, hj, rfl, h5 | ⟨rfl, h5⟩ | ⟨rfl, h5⟩⟩
      · exact next i hi j hj h5
      · rw [show j = m - 1 by omega]
        exact h.2
      · rw [show i = m - 1 by omega]
        exact hs _ _ h.2
  · refine .inr ⟨h0, h1, fun i him s => ⟨fun hl => ?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl, h5⟩ := h4 i him s (hc _ (h2 i him) s hl) hl
      refine ⟨j, hj, rfl, ?_⟩
      have hij : i ≠ j := fun e => hi _ (e ▸ hl)
      have ends : ∀ i j, i = 0 → j + 1 = m → link (g i) (g j) → m < 3 := by
        rintro i j rfl h6 h7
        by_contra h8
        exact h ⟨by omega, by rwa [show m - 1 = j by omega]⟩
      rcases h5 with h5 | h5 | ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact .inl h5
      · exact .inr h5
      · have := ends i j h5 h6 hl
        unfold Next; omega
      · have := ends j i h5 h6 (hs _ _ hl)
        unfold Next; omega
    · rintro ⟨j, hj, rfl, h5⟩
      exact next i him j hj h5

/-! ### The recursion -/

variable [DecidableEq R]

/-- The recursion of the mean weight for links between halves. -/
structure Recursion (link : R → R → Prop) (t : ℝ) (f : Finset R → ℝ) : Prop where
  empty : f ∅ = 1
  insert : ∀ v, ∀ S : Finset R, v ∉ S →
    f (insert v S) = f S - t * ∑ k ∈ S.filter (link v), f (S.erase k)

/-- The value for a path with `m` rows. -/
def pathValue (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 => pathValue t (m + 1) - t * pathValue t m

theorem pathValue_eq {a b : ℝ} (h : a + b = 1) :
    ∀ m, pathValue (a * b) m * (a - b) = a ^ (m + 1) - b ^ (m + 1)
  | 0 => by simp [pathValue]
  | 1 => by
    rw [pathValue]
    linear_combination (b - a) * h
  | m + 2 => by
    have h1 := pathValue_eq h (m + 1)
    have h2 := pathValue_eq h m
    rw [pathValue]
    linear_combination h1 - a * b * h2 - (a ^ (m + 2) - b ^ (m + 2)) * h

theorem ringValue_eq {a b : ℝ} (h : a + b = 1) (hab : a - b ≠ 0) (m : ℕ) :
    pathValue (a * b) (m + 2) - a * b * pathValue (a * b) m = a ^ (m + 2) + b ^ (m + 2) := by
  refine mul_right_cancel₀ hab ?_
  rw [sub_mul, pathValue_eq h, mul_assoc, pathValue_eq h]
  ring

namespace Recursion

variable {t : ℝ} {f : Finset R → ℝ} (hf : Recursion link t f)
include hf

omit [Fintype R] in
/-- Splitting off a path. Only links inside `S` matter. -/
theorem path (g : ℕ → R) : ∀ (m : ℕ) (S : Finset R), (∀ i < m, ∀ j < m, g i = g j → i = j) →
    (∀ i < m, g i ∈ S) → (∀ i < m, ∀ s ∈ S, link (g i) s ↔ ∃ j < m, s = g j ∧ Next i j) →
    f S = pathValue t m * f (S \ (range m).image g)
  | 0, S, _, _, _ => by simp [pathValue]
  | 1, S, _, hS, hl => by
    have h := hf.insert (g 0) (S.erase (g 0)) (notMem_erase _ _)
    rw [insert_erase (hS 0 one_pos), filter_eq_empty_iff.mpr, sum_empty, mul_zero, sub_zero] at h
    · rw [h, pathValue, one_mul]
      congr 1
      ext x
      simp [and_comm]
    · intro s hs h'
      obtain ⟨j, hj, -, h5⟩ := (hl 0 one_pos s (mem_of_mem_erase hs)).mp h'
      unfold Next at h5
      omega
  | m + 2, S, hi, hS, hl => by
    have hne : ∀ i < m + 1, g i ≠ g (m + 1) := fun i h e => by
      have := hi i (by omega) (m + 1) (by omega) e
      omega
    have hne' : ∀ i < m, g i ≠ g m := fun i h e => by
      have := hi i (by omega) m (by omega) e
      omega
    set T := S.erase (g (m + 1)) with hT
    have hTS : ∀ s ∈ T, s ∈ S := fun s hs => mem_of_mem_erase hs
    have hm : g m ∈ T := mem_erase.mpr ⟨hne m (by omega), hS m (by omega)⟩
    have h := hf.insert (g (m + 1)) T (notMem_erase _ _)
    have hN : T.filter (link (g (m + 1))) = {g m} := by
      ext s
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hs, h'⟩
        obtain ⟨j, hj, rfl, h5⟩ := (hl (m + 1) (by omega) s (hTS s hs)).mp h'
        unfold Next at h5
        rw [show j = m by omega]
      · rintro rfl
        exact ⟨hm, (hl (m + 1) (by omega) _ (hTS _ hm)).mpr ⟨m, by omega, rfl, .inr rfl⟩⟩
    rw [insert_erase (hS (m + 1) (by omega)), hN, sum_singleton] at h
    have h1 := path g (m + 1) T (fun i hi' j hj => hi i (by omega) j (by omega))
      (fun i hi' => mem_erase.mpr ⟨hne i hi', hS i (by omega)⟩) fun i hi' s hs => by
        rw [hl i (by omega) s (hTS s hs)]
        constructor
        · rintro ⟨j, hj, rfl, h5⟩
          have : j ≠ m + 1 := by rintro rfl; exact ne_of_mem_erase hs rfl
          exact ⟨j, by omega, rfl, h5⟩
        · rintro ⟨j, hj, rfl, h5⟩
          exact ⟨j, by omega, rfl, h5⟩
    have h2 := path g m (T.erase (g m)) (fun i hi' j hj => hi i (by omega) j (by omega))
      (fun i hi' => mem_erase.mpr ⟨hne' i hi', mem_erase.mpr ⟨hne i (by omega), hS i (by omega)⟩⟩)
      fun i hi' s hs => by
        rw [hl i (by omega) s (hTS s (mem_of_mem_erase hs))]
        constructor
        · rintro ⟨j, hj, rfl, h5⟩
          have h6 : j ≠ m + 1 := by rintro rfl; exact ne_of_mem_erase (mem_of_mem_erase hs) rfl
          have h7 : j ≠ m := by rintro rfl; exact ne_of_mem_erase hs rfl
          exact ⟨j, by omega, rfl, h5⟩
        · rintro ⟨j, hj, rfl, h5⟩
          exact ⟨j, by omega, rfl, h5⟩
    have e1 : T \ (range (m + 1)).image g = S \ (range (m + 2)).image g := by
      rw [range_add_one (n := m + 1), image_insert, hT, erase_sdiff_comm, ← sdiff_insert]
    have e2 : T.erase (g m) \ (range m).image g = S \ (range (m + 2)).image g := by
      rw [← e1, range_add_one (n := m), image_insert, erase_sdiff_comm, ← sdiff_insert]
    rw [h, h1, h2, e1, e2, pathValue]
    ring

omit [Fintype R] in
/-- Splitting off a ring. -/
theorem ring {g : ℕ → R} {m : ℕ} {S : Finset R} (hg : Piece link (RingNext (m + 3)) (m + 3) g)
    (hS : ∀ i < m + 3, g i ∈ S) :
    f S = (pathValue t (m + 3) - t * pathValue t (m + 1)) * f (S \ (range (m + 3)).image g) := by
  have hi := hg.inj
  have ne : ∀ i < m + 3, ∀ j < m + 3, i ≠ j → g i ≠ g j := fun i h j h' hij e =>
    hij (hi i h j h' e)
  set T := S.erase (g (m + 2)) with hT
  have mT : ∀ i < m + 2, g i ∈ T := fun i h =>
    mem_erase.mpr ⟨ne i (by omega) _ (by omega) (by omega), hS i (by omega)⟩
  have h := hf.insert (g (m + 2)) T (notMem_erase _ _)
  have hN : T.filter (link (g (m + 2))) = {g (m + 1), g 0} := by
    ext s
    rw [mem_filter, mem_insert, mem_singleton, hg.iff _ (by omega)]
    constructor
    · rintro ⟨hs, j, hj, rfl, h5⟩
      unfold RingNext Next at h5
      rcases (by omega : j = m + 1 ∨ j = 0) with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨mT _ (by omega), _, by omega, rfl, .inl (.inr rfl)⟩
      · exact ⟨mT _ (by omega), _, by omega, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
  rw [insert_erase (hS (m + 2) (by omega)), hN,
    sum_pair (ne _ (by omega) _ (by omega) (by omega))] at h
  have h1 := hf.path g (m + 2) T (fun i hi' j hj => hi i (by omega) j (by omega)) mT
    fun i hi' s hs => by
      rw [hg.iff i (by omega)]
      constructor
      · rintro ⟨j, hj, rfl, h5⟩
        have : j ≠ m + 2 := by rintro rfl; exact ne_of_mem_erase hs rfl
        exact ⟨j, by omega, rfl, by unfold RingNext Next at h5; unfold Next; omega⟩
      · rintro ⟨j, hj, rfl, h5⟩
        exact ⟨j, by omega, rfl, .inl h5⟩
  have h2 := hf.path g (m + 1) (T.erase (g (m + 1)))
    (fun i hi' j hj => hi i (by omega) j (by omega))
    (fun i hi' => mem_erase.mpr ⟨ne _ (by omega) _ (by omega) (by omega), mT i (by omega)⟩)
    fun i hi' s hs => by
      rw [hg.iff i (by omega)]
      constructor
      · rintro ⟨j, hj, rfl, h5⟩
        have h6 : j ≠ m + 2 := by rintro rfl; exact ne_of_mem_erase (mem_of_mem_erase hs) rfl
        have h7 : j ≠ m + 1 := by rintro rfl; exact ne_of_mem_erase hs rfl
        exact ⟨j, by omega, rfl, by unfold RingNext Next at h5; unfold Next; omega⟩
      · rintro ⟨j, hj, rfl, h5⟩
        exact ⟨j, by omega, rfl, .inl h5⟩
  have h3 := hf.path (fun i => g (i + 1)) (m + 1) (T.erase (g 0))
    (fun i hi' j hj e => by have := hi (i + 1) (by omega) (j + 1) (by omega) e; omega)
    (fun i hi' => mem_erase.mpr ⟨ne _ (by omega) _ (by omega) (by omega), mT _ (by omega)⟩)
    fun i hi' s hs => by
      rw [hg.iff (i + 1) (by omega)]
      constructor
      · rintro ⟨j, hj, rfl, h5⟩
        have h6 : j ≠ m + 2 := by rintro rfl; exact ne_of_mem_erase (mem_of_mem_erase hs) rfl
        have h7 : j ≠ 0 := by rintro rfl; exact ne_of_mem_erase hs rfl
        exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega)],
          by unfold RingNext Next at h5; unfold Next; omega⟩
      · rintro ⟨j, hj, rfl, h5⟩
        exact ⟨j + 1, by omega, rfl, .inl (by unfold Next at h5 ⊢; omega)⟩
  have e1 : T \ (range (m + 2)).image g = S \ (range (m + 3)).image g := by
    rw [range_add_one (n := m + 2), image_insert, hT, erase_sdiff_comm, ← sdiff_insert]
  have e2 : T.erase (g (m + 1)) \ (range (m + 1)).image g = S \ (range (m + 3)).image g := by
    rw [← e1, range_add_one (n := m + 1), image_insert, erase_sdiff_comm, ← sdiff_insert]
  have e3 : T.erase (g 0) \ (range (m + 1)).image (fun i => g (i + 1)) =
      S \ (range (m + 3)).image g := by
    rw [← e1, erase_sdiff_comm, ← sdiff_insert]
    congr 1
    ext s
    simp only [mem_insert, mem_image, mem_range]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨0, by omega, rfl⟩, ⟨j + 1, by omega, rfl⟩]
    · rintro ⟨j, hj, rfl⟩
      rcases j with - | j
      exacts [.inl rfl, .inr ⟨j, by omega, rfl⟩]
  rw [h, h1, h2, h3, e1, e2, e3, show pathValue t (m + 3) =
    pathValue t (m + 2) - t * pathValue t (m + 1) from rfl]
  ring

end Recursion

end SoftConflicts
