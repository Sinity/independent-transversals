module

public import FewRows.Sample
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Rings of rows

* `exists_ring_order`: a graph on at most seven vertices in which every vertex has two neighbours,
  and which has no triangle if there are six or seven vertices, is a cycle.
* `ConflictGraph.exists_ring`: if every label has conflict mass `1 / 2` and three patterns do not
  occur, then the conflicts form a ring: the rows lie on a circle, and one half of every row is
  joined completely to the other half of the next row.
-/

@[expose] public section

open Finset

namespace FewRows

variable {n : ℕ} [NeZero n]

lemma fin_val_succ (a : Fin n) :
    (a + 1).val = a.val + 1 ∨ a.val + 1 = n ∧ (a + 1).val = 0 := by
  have ha := a.2
  have e : (a + 1).val = (a.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.lt_or_ge (a.val + 1) n with h | h
  · exact .inl (by rw [e, Nat.mod_eq_of_lt h])
  · have h' : a.val + 1 = n := by omega
    exact .inr ⟨h', by rw [e, h', Nat.mod_self]⟩

lemma fin_add_one_add_one_ne (hn : 3 ≤ n) (a : Fin n) : a + 1 + 1 ≠ a := by
  intro h
  have := congrArg Fin.val h
  rcases fin_val_succ a with h1 | h1 <;> rcases fin_val_succ (a + 1) with h2 | h2 <;> omega

omit [NeZero n] in
/-- The cycle through a vertex, as a function on the natural numbers. -/
lemma exists_cycle_at (H : SimpleGraph (Fin n)) (h2 : ∀ i, (H.neighborSet i).ncard = 2)
    (v : Fin n) : ∃ (p : ℕ → Fin n) (m : ℕ), 3 ≤ m ∧ Set.InjOn p (range m) ∧ p 0 = v ∧ p m = v ∧
      (∀ i < m, H.Adj (p i) (p (i + 1))) ∧ ∀ w, H.Reachable v w ↔ ∃ i < m, p i = w := by
  have hc : H.IsCycles := fun v _ ↦ h2 v
  have hv : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
  obtain ⟨p, hp, hs⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hv
  have h3 := hp.three_le_length
  refine ⟨p.getVert, p.length, h3, fun a ha b hb h ↦ ?_, p.getVert_zero, p.getVert_length,
    fun i hi ↦ p.adj_getVert_succ hi, fun w ↦ ?_⟩
  · rw [coe_range] at ha hb
    exact hp.getVert_injOn' ha hb h
  · have hw : H.Reachable v w ↔ w ∈ p.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hs, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
    rw [hw, SimpleGraph.Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨i, hi, hl⟩
      rcases hl.lt_or_eq with hl | rfl
      · exact ⟨i, hl, hi⟩
      · exact ⟨0, by omega, by rw [← hi, p.getVert_zero, p.getVert_length]⟩
    · rintro ⟨i, hl, hi⟩
      exact ⟨i, hi, hl.le⟩

/-- A graph with at most seven vertices, two neighbours at every vertex, and no triangle if it has
at least six vertices, is a cycle: `pos` numbers the vertices around it. -/
theorem exists_ring_order (hn : 3 ≤ n) (hn' : n ≤ 7) (H : SimpleGraph (Fin n))
    (h2 : ∀ i, (H.neighborSet i).ncard = 2)
    (triangle : 6 ≤ n → ∀ i j k, H.Adj i j → H.Adj j k → ¬ H.Adj k i) :
    ∃ pos : Equiv.Perm (Fin n), ∀ i j, H.Adj i j ↔ pos j = pos i + 1 ∨ pos i = pos j + 1 := by
  obtain ⟨p, m, hm, inj, h0, hlast, adj, reach⟩ := exists_cycle_at H h2 0
  have card_image {q : ℕ → Fin n} {k : ℕ} (hq : Set.InjOn q (range k)) :
      #((range k).image q) = k := by rw [card_image_of_injOn hq, card_range]
  have four {q : ℕ → Fin n} {k : ℕ} (h6 : 6 ≤ n) (hk : 3 ≤ k) (hq : q k = q 0)
      (ha : ∀ i < k, H.Adj (q i) (q (i + 1))) : 4 ≤ k := by
    by_contra h
    obtain rfl : k = 3 := by omega
    exact triangle h6 _ _ _ (ha 0 (by omega)) (ha 1 (by omega)) (hq ▸ ha 2 (by omega))
  have all : ∀ w, ∃ i < m, p i = w := by
    by_contra! hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨q, k, hk, injq, hq0, hqlast, adjq, reachq⟩ := exists_cycle_at H h2 w
    have disj : Disjoint ((range m).image p) ((range k).image q) := by
      rw [disjoint_left]
      intro v h1 h1'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      obtain ⟨j, hj, e⟩ := mem_image.mp h1'
      have r1 := (reach (p i)).mpr ⟨i, mem_range.mp hi, rfl⟩
      have r2 := (reachq (p i)).mpr ⟨j, mem_range.mp hj, e⟩
      obtain ⟨i, hi, e⟩ := (reach w).mp (r1.trans r2.symm)
      exact hw i hi e
    have le := card_le_univ (((range m).image p) ∪ ((range k).image q))
    rw [card_union_of_disjoint disj, card_image inj, card_image injq, Fintype.card_fin] at le
    have h1 := four (by omega) hm (hlast.trans h0.symm) adj
    have h2 := four (by omega) hk (hqlast.trans hq0.symm) adjq
    omega
  obtain rfl : m = n := by
    have : (range m).image p = univ := eq_univ_of_forall fun w ↦ by
      obtain ⟨i, hi, e⟩ := all w
      exact mem_image.mpr ⟨i, mem_range.mpr hi, e⟩
    rw [← card_image inj, this, card_univ, Fintype.card_fin]
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective (fun a ↦ p a) <|
    Finite.injective_iff_bijective.mp fun a b h ↦
      Fin.ext (inj (by simp) (by simp) h)
  have step (a : Fin m) : H.Adj (e a) (e (a + 1)) := by
    have := adj a a.2
    change H.Adj (p a) (p (a + 1).val)
    rcases fin_val_succ a with h | ⟨h, h'⟩
    · rwa [h]
    · rwa [h', h0, ← hlast, ← congrArg p h]
  refine ⟨e.symm, fun i j ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    have prev : H.Adj (e a) (e (a - 1)) := by simpa using (step (a - 1)).symm
    have ne : e (a + 1) ≠ e (a - 1) := fun h ↦
      fin_add_one_add_one_ne hn (a - 1) (by simpa using e.injective h)
    have : ({e (a + 1), e (a - 1)} : Set (Fin m)) = H.neighborSet (e a) :=
      Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [step a, prev])
        (by rw [h2, Set.ncard_pair ne])
    have hb : e b ∈ ({e (a + 1), e (a - 1)} : Set (Fin m)) := this ▸ h
    rcases hb with hb | hb
    · exact .inl (e.injective hb)
    · exact .inr (by rw [e.injective hb, sub_add_cancel])
  · rintro (h | h)
    · simpa [← h] using step (e.symm i)
    · simpa [← h] using (step (e.symm j)).symm

namespace ConflictGraph

variable {V : Type*} [Fintype V] (G : ConflictGraph V (Fin n))

omit [NeZero n] in
lemma exists_row (r : Fin n) : ∃ v, G.row v = r := by
  by_contra! h
  have := G.sum_row r
  simp [h] at this

omit [NeZero n] in
/-- A label outside two given rows. -/
lemma exists_row_ne (hn : 3 ≤ n) (i j : Fin n) : ∃ v, i ≠ G.row v ∧ j ≠ G.row v := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ ({i, j} : Finset (Fin n)) := by
    by_contra! hr
    have := (card_le_card (fun r _ ↦ hr r : univ ⊆ ({i, j} : Finset (Fin n)))).trans card_le_two
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨v, rfl⟩ := G.exists_row r
  simp only [mem_insert, mem_singleton, not_or] at hr
  exact ⟨v, Ne.symm hr.1, Ne.symm hr.2⟩

open scoped Classical in
/-- The conflicts form a ring: `pos` numbers the rows around a circle, and the labels in `A`, which
have weight `1 / 2` in every row, are in conflict exactly with the labels outside `A` in the next
row. -/
def HasRing : Prop :=
  ∃ (pos : Equiv.Perm (Fin n)) (A : Set V),
    (∀ i, ∑ v, (if G.row v = i ∧ v ∈ A then G.weight v else 0) = 1 / 2) ∧
    ∀ u v, G.c u v = 1 ↔
      (pos (G.row v) = pos (G.row u) + 1 ∧ u ∈ A ∧ v ∉ A) ∨
      (pos (G.row u) = pos (G.row v) + 1 ∧ v ∈ A ∧ u ∉ A)

open scoped Classical in
/-- Conflicts with mass `1 / 2` at every label form a ring, if every label has conflicts in only
one other row, if two linked halves are joined completely, and if there are no three linked rows
among six or seven. -/
theorem exists_ring (hn : 3 ≤ n) (hn' : n ≤ 7) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (half : ∀ u, ∑ v, G.weight v * G.c u v = 1 / 2)
    (one_row : ∀ u v w, G.c u v = 1 → G.c u w = 1 → G.row v = G.row w)
    (full : ∀ x x' y y', G.row x = G.row x' → G.row y = G.row y' →
      G.c x y = 1 → G.c x' y' = 1 → G.c x y' = 1)
    (triangle : 6 ≤ n → ∀ x x' y y' z z', G.row x = G.row x' → G.row y = G.row y' →
      G.row z = G.row z' → G.c x y = 1 → G.c y' z = 1 → G.c x' z' ≠ 1) : G.HasRing := by
  have ex (u : V) : ∃ v, G.c u v = 1 := by
    by_contra! h
    have := half u
    simp [fun v ↦ (G.c_eq u v).resolve_right (h v)] at this
  choose g hg using ex
  -- the row in which `u` has conflicts
  let f (u : V) : Fin n := G.row (g u)
  have hf {u v : V} (h : G.c u v = 1) : f u = G.row v := one_row u _ v (hg u) h
  have symm {u v : V} (h : G.c u v = 1) : G.c v u = 1 := by rw [G.c_symm, h]
  have link (u v : V) : G.c u v = 1 ↔ f u = G.row v ∧ f v = G.row u :=
    ⟨fun h ↦ ⟨hf h, hf (symm h)⟩, fun h ↦ full u (g v) (g u) v h.2.symm h.1 (hg u) (symm (hg v))⟩
  have hfg (u : V) : f (g u) = G.row u := hf (symm (hg u))
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ ∃ u, G.row u = i ∧ f u = j
      symm := ⟨fun i j ⟨u, hu, hj⟩ ↦ ⟨g u, hj, (hfg u).trans hu⟩⟩
      loopless := ⟨fun i ⟨u, hu, hi⟩ ↦ by
        have := loop u (g u) (hu.trans hi.symm)
        rw [hg u] at this
        exact one_ne_zero this⟩ }
  have part (i j : Fin n) : ∑ v, (if G.row v = i ∧ f v = j then G.weight v else 0) =
      if H.Adj i j then 1 / 2 else 0 := by
    split_ifs with h
    · obtain ⟨u, rfl, rfl⟩ := h
      rw [← half (g u)]
      refine sum_congr rfl fun v _ ↦ ?_
      have : G.c (g u) v = 1 ↔ G.row v = G.row u ∧ f v = f u := by
        rw [link, hfg, eq_comm]
      split_ifs with h
      · rw [this.mpr h, mul_one]
      · rw [(G.c_eq _ _).resolve_right (mt this.mp h), mul_zero]
    · exact sum_eq_zero fun v _ ↦ ite_eq_right fun hv ↦ h ⟨v, hv⟩
  have degree (i : Fin n) : (H.neighborSet i).ncard = 2 := by
    have e : ∑ j, ∑ v, (if G.row v = i ∧ f v = j then G.weight v else 0) = 1 := by
      rw [sum_comm, ← G.sum_row i]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hv : G.row v = i <;> simp [hv]
    simp only [part, ← sum_filter, sum_const, nsmul_eq_mul] at e
    have : (#{j | H.Adj i j} : ℝ) = 2 := by linarith
    rw [Set.ncard_eq_toFinset_card']
    have e' : (H.neighborSet i).toFinset = ({j | H.Adj i j} : Finset (Fin n)) := by ext; simp
    rw [e']
    exact_mod_cast this
  obtain ⟨pos, hpos⟩ := exists_ring_order hn hn' H degree fun h6 i j k h1 h2 h3 ↦ by
    obtain ⟨x, hx, hxy⟩ := h1
    obtain ⟨y', hy, hyz⟩ := h2
    obtain ⟨z', hz, hzx⟩ := h3
    exact triangle h6 x (g z') (g x) y' (g y') z' (hx.trans hzx.symm) (hxy.trans hy.symm)
      (hyz.trans hz.symm) (hg x) (hg y') (symm (hg z'))
  have next (u : V) : pos (f u) = pos (G.row u) + 1 ∨ pos (G.row u) = pos (f u) + 1 :=
    (hpos _ _).mp ⟨u, rfl, rfl⟩
  have not_both {i j : Fin n} (h : pos i = pos j + 1) : pos j ≠ pos i + 1 := fun h' ↦
    fin_add_one_add_one_ne hn (pos j) (by rw [← h, ← h'])
  refine ⟨pos, {u | pos (f u) = pos (G.row u) + 1}, fun i ↦ ?_, fun u v ↦ ?_⟩
  · have hi : H.Adj i (pos.symm (pos i + 1)) := (hpos _ _).mpr (.inl (by simp))
    have := part i (pos.symm (pos i + 1))
    rw [ite_eq_left hi] at this
    rw [← this]
    refine sum_congr rfl fun v _ ↦ ?_
    have e : G.row v = i ∧ v ∈ {u | pos (f u) = pos (G.row u) + 1} ↔
        G.row v = i ∧ f v = pos.symm (pos i + 1) := and_congr_right fun hv ↦ by
      rw [Set.mem_ofPred_eq, hv, Equiv.eq_symm_apply]
    by_cases h : G.row v = i ∧ f v = pos.symm (pos i + 1)
    · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt e.mp h)]
  · rw [link]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      have := next u
      rw [h1] at this
      exact this.imp (fun h ↦ ⟨h, h, not_both h⟩) fun h ↦ ⟨h, h, not_both h⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
      · have h3 := (next v).resolve_left h2
        exact ⟨pos.injective (h1.trans h.symm), pos.injective (add_right_cancel (h3.symm.trans h))⟩
      · have h3 := (next u).resolve_left h2
        exact ⟨pos.injective (add_right_cancel (h3.symm.trans h)), pos.injective (h1.trans h.symm)⟩

end ConflictGraph

end FewRows
