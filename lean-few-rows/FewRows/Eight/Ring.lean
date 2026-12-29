module

public import FewRows.Ring
import Mathlib.Tactic.Linarith

/-!
# Eight rows from the local equality conditions

This adapts the cycle and half-row arguments of `FewRows.Ring`. We reuse
`exists_cycle_at` and `HasRing`. In addition to triangles we exclude squares.
The hypotheses on short cycles use the rows faced by the labels, so the
probability argument can expose both halves of each row directly.
-/

@[expose] public section

open Finset

namespace FewRows

/-- Two disjoint cycles of length at least five need at least ten vertices. -/
theorem exists_ring_order_of_no_short_cycles {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hn' : n ≤ 9)
    (H : SimpleGraph (Fin n)) (h2 : ∀ i, (H.neighborSet i).ncard = 2)
    (triangle : ∀ i j k, H.Adj i j → H.Adj j k → ¬ H.Adj k i)
    (square : ∀ i j k l, i ≠ k → j ≠ l → H.Adj i j → H.Adj j k → H.Adj k l → ¬ H.Adj l i) :
    ∃ pos : Equiv.Perm (Fin n), ∀ i j, H.Adj i j ↔ pos j = pos i + 1 ∨ pos i = pos j + 1 := by
  obtain ⟨p, m, hm, inj, h0, hlast, adj, reach⟩ := exists_cycle_at H h2 0
  have card_image {q : ℕ → Fin n} {k : ℕ} (hq : Set.InjOn q (range k)) :
      #((range k).image q) = k := by rw [card_image_of_injOn hq, card_range]
  have five {q : ℕ → Fin n} {k : ℕ} (hk : 3 ≤ k) (hinj : Set.InjOn q (range k))
      (hq : q k = q 0) (ha : ∀ i < k, H.Adj (q i) (q (i + 1))) : 5 ≤ k := by
    by_contra h
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact triangle _ _ _ (ha 0 (by decide)) (ha 1 (by decide)) (hq ▸ ha 2 (by decide))
    · have h02 : q 0 ≠ q 2 := fun e ↦ (by decide : (0 : ℕ) ≠ 2) (hinj (by simp) (by simp) e)
      have h13 : q 1 ≠ q 3 := fun e ↦ (by decide : (1 : ℕ) ≠ 3) (hinj (by simp) (by simp) e)
      exact square _ _ _ _ h02 h13 (ha 0 (by decide)) (ha 1 (by decide)) (ha 2 (by decide))
        (hq ▸ ha 3 (by decide))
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
    have h1 := five hm inj (hlast.trans h0.symm) adj
    have h2 := five hk injq (hqlast.trans hq0.symm) adjq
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

variable {V : Type*} [Fintype V] (G : ConflictGraph V (Fin 8))

/-- Some label of row `i` faces row `j` according to `f`. -/
def Faces (f : V → Fin 8) (i j : Fin 8) : Prop := ∃ u, G.row u = i ∧ f u = j

open scoped Classical in
/-- Saturation and complete links to a single destination per label force a
ring once triangles and squares of mutually facing halves are excluded. -/
theorem exists_ring_eight (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (half : ∀ u, ∑ v, G.weight v * G.c u v = 1 / 2)
    (one_row : ∀ u v w, G.c u v = 1 → G.c u w = 1 → G.row v = G.row w)
    (full : ∀ x x' y y', G.row x = G.row x' → G.row y = G.row y' →
      G.c x y = 1 → G.c x' y' = 1 → G.c x y' = 1)
    (cycles : ∀ f : V → Fin 8, (∀ u v, G.c u v = 1 ↔ f u = G.row v ∧ f v = G.row u) →
      (∀ i j, G.Faces f i j → i ≠ j) →
      (∀ i j, G.Faces f i j → G.Faces f j i) →
      (∀ i j k, G.Faces f i j → G.Faces f j k → ¬ G.Faces f k i) ∧
      (∀ i j k l, i ≠ k → j ≠ l → G.Faces f i j → G.Faces f j k →
        G.Faces f k l → ¬ G.Faces f l i)) : G.HasRing := by
  have ex (u : V) : ∃ v, G.c u v = 1 := by
    by_contra! h
    have := half u
    simp [fun v ↦ (G.c_eq u v).resolve_right (h v)] at this
  choose g hg using ex
  -- the row in which `u` has conflicts
  let f (u : V) : Fin 8 := G.row (g u)
  have hf {u v : V} (h : G.c u v = 1) : f u = G.row v := one_row u _ v (hg u) h
  have symm {u v : V} (h : G.c u v = 1) : G.c v u = 1 := by rw [G.c_symm, h]
  have link (u v : V) : G.c u v = 1 ↔ f u = G.row v ∧ f v = G.row u :=
    ⟨fun h ↦ ⟨hf h, hf (symm h)⟩, fun h ↦ full u (g v) (g u) v h.2.symm h.1 (hg u) (symm (hg v))⟩
  have hfg (u : V) : f (g u) = G.row u := hf (symm (hg u))
  let H : SimpleGraph (Fin 8) :=
    { Adj := G.Faces f
      symm := ⟨fun i j ⟨u, hu, hj⟩ ↦ ⟨g u, hj, (hfg u).trans hu⟩⟩
      loopless := ⟨fun i ⟨u, hu, hi⟩ ↦ by
        have := loop u (g u) (hu.trans hi.symm)
        rw [hg u] at this
        exact one_ne_zero this⟩ }
  have part (i j : Fin 8) : ∑ v, (if G.row v = i ∧ f v = j then G.weight v else 0) =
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
  have degree (i : Fin 8) : (H.neighborSet i).ncard = 2 := by
    have e : ∑ j, ∑ v, (if G.row v = i ∧ f v = j then G.weight v else 0) = 1 := by
      rw [sum_comm, ← G.sum_row i]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hv : G.row v = i <;> simp [hv]
    simp only [part, ← sum_filter, sum_const, nsmul_eq_mul] at e
    have : (#{j | H.Adj i j} : ℝ) = 2 := by linarith
    rw [Set.ncard_eq_toFinset_card']
    have e' : (H.neighborSet i).toFinset = ({j | H.Adj i j} : Finset (Fin 8)) := by ext; simp
    rw [e']
    exact_mod_cast this
  obtain ⟨triangle, square⟩ := cycles f link
    (fun i j (h : H.Adj i j) ↦ h.ne) (fun i j (h : H.Adj i j) ↦ h.symm)
  obtain ⟨pos, hpos⟩ := exists_ring_order_of_no_short_cycles (by decide) (by decide)
    H degree triangle square
  have next (u : V) : pos (f u) = pos (G.row u) + 1 ∨ pos (G.row u) = pos (f u) + 1 :=
    (hpos _ _).mp ⟨u, rfl, rfl⟩
  have not_both {i j : Fin 8} (h : pos i = pos j + 1) : pos j ≠ pos i + 1 := fun h' ↦
    fin_add_one_add_one_ne (by decide) (pos j) (by rw [← h, ← h'])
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
