import CacPart
import CacFinal

/-!
# Systems without a strong law (Theorem 6.1, part 3)
-/

namespace Cactus
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

/-- `G` has no strong law, but all systems with fewer rows have one, and so have all systems with the
same rows, the same row graph and more conflicts. Only systems are considered for which the number of
independent cycles of the row graph is in the class `q`. -/
structure MinimalIn (q : ℤ → Prop) (G : SimpleGraph (I × Fin (2 * 2))) : Prop where
  down : ∀ x y, x ≤ y → q y → q x
  mem : q (beta (Thick.rowsOf G))
  rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)
  deg : ∀ v, (G.neighborSet v).ncard ≤ 2
  none : ¬ ∃ P, Strong G P
  fewer : Fewer q (Fintype.card I)
  more : ∀ G' : SimpleGraph (I × Fin (2 * 2)), G < G' → Thick.rowsOf G' = Thick.rowsOf G →
    (∀ i a b, ¬ G'.Adj (i, a) (i, b)) → (∀ v, (G'.neighborSet v).ncard ≤ 2) → ∃ P, Strong G' P

variable {q : ℤ → Prop} {G : SimpleGraph (I × Fin (2 * 2))}

lemma MinimalIn.sys (h : MinimalIn q G) : Sys (G : SimpleGraph (I × L)) := sys_of h.rows h.deg

/-- a proper part of a system on the same rows has a strong law -/
lemma MinimalIn.part (h : MinimalIn q G) {G' : SimpleGraph (I × L)} (S : Sys G') {A : Finset I} {i : I}
    (hi : i ∉ A) (hb : beta (Thick.rowsOf (sub G' A)) ≤ beta (Thick.rowsOf G)) :
    SL G' (fun j : A => j.1) A :=
  SL.of_fewer h.down h.fewer S (card_lt_univ_of_notMem hi) (h.down _ _ hb h.mem)

lemma MinimalIn.nonempty (h : MinimalIn q G) : Nonempty I := by
  by_contra hI
  rw [not_nonempty_iff] at hI
  exact h.none (cactus_strong G h.rows h.deg fun u => isEmptyElim u)

/-- no part with at least two rows that is a cactus shares only one row with the rest -/
theorem MinimalIn.block (h : MinimalIn q G) {B C : Finset I} {c : I} (cover : B ∪ C = univ)
    (share : B ∩ C = {c}) (sep : ∀ i ∈ B, i ≠ c → ∀ j ∈ C, j ≠ c → ∀ a b, ¬ G.Adj (i, a) (j, b))
    (two : 2 ≤ B.card) : ¬ IsCactus (Thick.rowsOf (sub G B)) := by
  intro hc
  obtain ⟨b, hb, hbc⟩ := exists_mem_ne (by omega : 1 < B.card) c
  have hbC : b ∉ C := fun h' => hbc (mem_singleton.1 (share ▸ mem_inter.2 ⟨hb, h'⟩))
  have cB : c ∈ B := (mem_inter.1 (share ▸ mem_singleton_self c)).1
  refine h.none ((strong_iff G).2 (SL.union h.sys cover share
    (fun i hi hic j hj hjc a b hab => sep j hj hjc i hi hic b a hab.symm) (h.part h.sys hbC (beta_sub G C))
    (RL.of_cactus all_cycles links h.rows h.deg cB hc)))

/-- the rows are not the union of two parts without conflicts between them -/
theorem MinimalIn.connected (h : MinimalIn q G) : (Thick.rowsOf G).Connected := by
  obtain ⟨c⟩ := h.nonempty
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  by_contra hn
  push Not at hn
  obtain ⟨w, hw⟩ := hn c
  set C : Finset I := {i | (Thick.rowsOf G).Reachable c i} with hC
  set B : Finset I := {i | ¬ (Thick.rowsOf G).Reachable c i} with hB
  have hcC : c ∈ C := by simp [hC]
  have hcB : c ∉ B := by simp [hB]
  have hwC : w ∉ C := by simpa [hC] using hw
  have no : ∀ i ∈ C, ∀ j ∈ B, ∀ a b, ¬ G.Adj (i, a) (j, b) := fun i hi j hj a b e => by
    have hi := (mem_filter.1 hi).2
    refine (mem_filter.1 hj).2 (hi.trans (SimpleGraph.Adj.reachable ⟨fun h => ?_, a, b, e⟩))
    exact (mem_filter.1 hj).2 (h ▸ hi)
  have R := (h.part h.sys hcB (beta_sub G B)).rooted (c := c) fun j a b => no c hcC j.1 j.2 a b
  refine h.none ((strong_iff G).2 (SL.union h.sys (B := insert c B) (C := C) (c := c) ?_ ?_ ?_
    (h.part h.sys hwC (beta_sub G C)) ?_))
  · ext i
    by_cases hi : (Thick.rowsOf G).Reachable c i <;> simp [hC, hB, hi]
  · ext i
    simp only [mem_inter, mem_insert, mem_singleton, hC, hB, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h | h, h'⟩; exacts [h, absurd h' h]
    · rintro rfl; exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
  · intro i hi hic j hj hjc
    exact no i hi j ((mem_insert.1 hj).resolve_left hjc)
  · rw [erase_insert hcB]; exact R

/-- **no link contains a `K₂₂`** -/
theorem MinimalIn.no_K22 (h : MinimalIn q G) {i j : I} {a a' b b' : Fin 4} (ha : a ≠ a') (hb : b ≠ b') :
    ¬ (G.Adj (i, a) (j, b) ∧ G.Adj (i, a) (j, b') ∧ G.Adj (i, a') (j, b) ∧ G.Adj (i, a') (j, b')) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hij : i ≠ j := by rintro rfl; exact h.rows _ _ _ h1
  obtain ⟨ρ, r0, r1⟩ : ∃ ρ : Equiv.Perm L, ρ 0 = a ∧ ρ 1 = a' := by
    exact perm01 a a' ha
  obtain ⟨σ, s2, s3⟩ : ∃ σ : Equiv.Perm L, σ 2 = b ∧ σ 3 = b' := by
    exact perm23 b b' hb
  set π : I → Equiv.Perm L := fun x => if x = i then ρ else if x = j then σ else 1 with hπ
  have pi : π i = ρ := by simp [hπ]
  have pj : π j = σ := by simp [hπ, hij.symm]
  have S := h.sys.ren π
  have hK : ∀ x y : L, x < 2 → 2 ≤ y → (ren G π).Adj (i, x) (j, y) := by
    intro x y hx hy
    change G.Adj (i, π i x) (j, π j y)
    rw [pi, pj]
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    have hy : y = 2 ∨ y = 3 := by revert y; decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [r0, r1, s2, s3] <;> assumption
  have hr : Thick.rowsOf (d := 2) (ren G π) = Thick.rowsOf G := by
    ext x y
    refine and_congr_right fun _ => ⟨fun ⟨a, b, e⟩ => ⟨_, _, e⟩, fun ⟨a, b, e⟩ => ?_⟩
    refine ⟨(π x).symm a, (π y).symm b, ?_⟩
    change G.Adj (x, π x ((π x).symm a)) (y, π y ((π y).symm b))
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h.none ((strong_iff G).2 (SL.of_ren (π := π) (SL.contract S hij hK
    (h.part (ctr_sys S i j) (notMem_erase j univ) ((beta_ctr S hij hK).trans (by rw [hr]))))))

/-- a graph on two vertices has no cycle -/
lemma cactus_two {V : Type*} [Fintype V] (T : SimpleGraph V) (h : Fintype.card V ≤ 2) : IsCactus T := by
  intro u v p q hp
  have h1 := hp.three_le_length
  have h2 := hp.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support] at h2
  omega

/-- **every row has at least two neighbours** -/
theorem MinimalIn.two_neighbors (h : MinimalIn q G) (i : I) : ∃ j j', j ≠ j' ∧ (Thick.rowsOf G).Adj i j ∧
    (Thick.rowsOf G).Adj i j' := by
  by_contra hn
  push Not at hn
  -- a row that is the only possible neighbour
  obtain ⟨c, hci, hc⟩ : ∃ c, c ≠ i ∧ ∀ j, (Thick.rowsOf G).Adj i j → j = c := by
    by_cases h1 : ∃ j, (Thick.rowsOf G).Adj i j
    · obtain ⟨c, hc⟩ := h1
      exact ⟨c, hc.ne', fun j hj => by_contra fun hne => hn j c hne hj hc⟩
    · push Not at h1
      by_cases h2 : ∃ c, c ≠ i
      · obtain ⟨c, hc⟩ := h2; exact ⟨c, hc, fun j hj => absurd hj (h1 j)⟩
      · push Not at h2
        refine absurd (cactus_strong G h.rows h.deg (cactus_two _ ?_)) h.none
        exact (Fintype.card_le_one_iff.2 fun a b => (h2 a).trans (h2 b).symm).trans one_le_two
  refine h.block (B := {i, c}) (C := univ.erase i) (c := c) ?_ ?_ (fun x hx hxc y _ hyc a b e => ?_)
    (card_pair hci.symm).ge (cactus_two _ (by rw [Fintype.card_coe]; exact card_le_two))
  · ext x; by_cases hx : x = i <;> simp [hx]
  · ext x
    simp only [mem_inter, mem_insert, mem_singleton, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨h | h, h'⟩; exacts [absurd h h', h]
    · rintro rfl; exact ⟨Or.inr rfl, hci⟩
  · obtain rfl : x = i := by
      rcases mem_insert.1 hx with h | h; exacts [h, absurd (mem_singleton.1 h) hxc]
    by_cases hxy : x = y
    · subst hxy; exact h.rows _ _ _ e
    · exact hyc (hc y ⟨hxy, a, b, e⟩)

/-! ### Seven successive rows -/

/-- the system with one more conflict -/
def plus (G : SimpleGraph (I × L)) (v w : I × L) : SimpleGraph (I × L) := G ⊔ SimpleGraph.edge v w

/-- no conflict can be added between two labels of different rows with exactly one conflict each -/
lemma MinimalIn.saturated (h : MinimalIn q G) {i j : I} (adj' : (Thick.rowsOf G).Adj i j) {a b : L}
    (ha : dg (G : SimpleGraph (I × L)) univ i a = 1) (hb : dg (G : SimpleGraph (I × L)) univ j b = 1) :
    G.Adj (i, a) (j, b) := by
  have hij := adj'.ne
  by_contra hn
  set G' := plus G (i, a) (j, b) with hG'
  have adj : ∀ v w, G'.Adj v w ↔ G.Adj v w ∨ (v = (i, a) ∧ w = (j, b)) ∨ (v = (j, b) ∧ w = (i, a)) := by
    intro v w
    simp only [hG', plus, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
    · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩, fun h => hij (Prod.ext_iff.1 h).1⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, fun h => hij (Prod.ext_iff.1 h).1.symm⟩
  have dgn : ∀ v : I × L, dg (G : SimpleGraph (I × L)) univ v.1 v.2 = (G.neighborSet v).ncard := fun v => by
    have e : G.neighborSet v = ((univ.filter fun w : I × L => G.Adj v w : Finset (I × L)) :
        Set (I × L)) := by ext w; simp
    rw [e, Set.ncard_coe_finset, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    unfold dout cf
    rw [card_filter]
    simp
  have na : (G.neighborSet (i, a)).ncard = 1 := by rw [← dgn]; exact ha
  have nb : (G.neighborSet (j, b)).ncard = 1 := by rw [← dgn]; exact hb
  have hr : ∀ x y z, ¬ G'.Adj (x, y) (x, z) := fun x y z e => by
    rcases (adj _ _).1 e with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.rows _ _ _ h'
    · exact hij ((Prod.ext_iff.1 h1).1.symm.trans (Prod.ext_iff.1 h2).1)
    · exact hij ((Prod.ext_iff.1 h2).1.symm.trans (Prod.ext_iff.1 h1).1)
  have hd : ∀ v, (G'.neighborSet v).ncard ≤ 2 := fun v => by
    by_cases hv : v = (i, a)
    · subst hv
      have : G'.neighborSet (i, a) ⊆ insert (j, b) (G.neighborSet (i, a)) := fun w hw => by
        rcases (adj _ _).1 hw with h' | ⟨-, h2⟩ | ⟨h1, -⟩
        · exact Or.inr h'
        · exact Or.inl h2
        · exact absurd (Prod.ext_iff.1 h1).1 hij
      refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
      rw [na]
    · by_cases hv' : v = (j, b)
      · subst hv'
        have : G'.neighborSet (j, b) ⊆ insert (i, a) (G.neighborSet (j, b)) := fun w hw => by
          rcases (adj _ _).1 hw with h' | ⟨h1, -⟩ | ⟨-, h2⟩
          · exact Or.inr h'
          · exact absurd (Prod.ext_iff.1 h1).1.symm hij
          · exact Or.inl h2
        refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
        rw [nb]
      · have : G'.neighborSet v ⊆ G.neighborSet v := fun w hw => by
          rcases (adj _ _).1 hw with h' | ⟨h1, -⟩ | ⟨h1, -⟩
          exacts [h', absurd h1 hv, absurd h1 hv']
        exact (Set.ncard_le_ncard this (Set.toFinite _)).trans (h.deg v)
  obtain ⟨P, p1, p2, p3, p4⟩ := h.more G' (lt_of_le_of_ne (fun v w e => (adj v w).2 (Or.inl e))
    fun e => hn (e ▸ (adj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by
      ext x y
      constructor
      · rintro ⟨hxy, c, d, e⟩
        rcases (adj _ _).1 e with e | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hxy, c, d, e⟩
        · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h1
          obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h2
          exact adj'
        · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h1
          obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h2
          exact adj'.symm
      · rintro ⟨hxy, c, d, e⟩
        exact ⟨hxy, c, d, (adj _ _).2 (Or.inl e)⟩) hr hd
  refine h.none ⟨P, p1, p2, fun z hz x y e => p3 z hz x y ((adj _ _).2 (Or.inl e)),
    fun S hS W hW => p4 S hS W fun r hr => ?_⟩
  have : Hosts G r ⊆ Hosts G' r := by
    intro x hx
    unfold Hosts at hx ⊢
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, fun w hw => ?_⟩
    have h0 : ∀ v : I × L, (G.neighborSet v).ncard = 1 → ∃ w, G.Adj v w := fun v hv => by
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 hv
      exact ⟨w, by have : w ∈ G.neighborSet v := by rw [hw]; rfl
                   exact this⟩
    rcases (adj _ _).1 hw with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hx.2 w h
    · obtain ⟨w', h'⟩ := h0 _ na; rw [← h] at h'; exact hx.2 w' h'
    · obtain ⟨w', h'⟩ := h0 _ nb; rw [← h] at h'; exact hx.2 w' h'
  exact ((hW r hr).wt.mono this).weight

/-- the system without the rows `W` and with the conflicts `M` between `u` and `v` -/
def cut (G : SimpleGraph (I × L)) (W : Finset I) (u v : I) (huv : u ≠ v) (M : Lk) :
    SimpleGraph (I × L) where
  Adj p q := (G.Adj p q ∧ p.1 ∉ W ∧ q.1 ∉ W) ∨ (p.1 = u ∧ q.1 = v ∧ M p.2 q.2 = true) ∨
    (p.1 = v ∧ q.1 = u ∧ M q.2 p.2 = true)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    exacts [Or.inl ⟨h1.symm, h3, h2⟩, Or.inr (Or.inr ⟨h2, h1, h3⟩), Or.inr (Or.inl ⟨h2, h1, h3⟩)]⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    exacts [G.loopless.irrefl _ h1, huv (h1.symm.trans h2), huv (h2.symm.trans h1)]⟩

omit [Fintype I] in
lemma dout_cut {G : SimpleGraph (I × L)} {W : Finset I} {u v : I} {huv : u ≠ v} {M : Lk} (i j : I)
    (a : L) : dout (cf (cut G W u v huv M) i j) a ≤ (if j ∈ W then 0 else dout (cf G i j) a)
      + (if j = v then (if i = u then dout M a else 0) else 0)
      + if j = u then (if i = v then din M a else 0) else 0 := by
  have key : ∀ y : L, cf (cut G W u v huv M) i j a y = true →
      (j ∉ W ∧ cf G i j a y = true) ∨ ((j = v ∧ i = u) ∧ M a y = true) ∨
        ((j = u ∧ i = v) ∧ M y a = true) := fun y hy => by
    rcases cf_true hy with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h3, by simpa [cf] using h1⟩
    · exact Or.inr (Or.inl ⟨⟨h2, h1⟩, h3⟩)
    · exact Or.inr (Or.inr ⟨⟨h2, h1⟩, h3⟩)
  have e1 : (if j ∈ W then 0 else dout (cf G i j) a) = #{y | j ∉ W ∧ cf G i j a y = true} := by
    unfold dout; split_ifs with h <;> simp [h]
  have e2 : (if j = v then (if i = u then dout M a else 0) else 0)
      = #{y | (j = v ∧ i = u) ∧ M a y = true} := by
    unfold dout; split_ifs with h h' <;> simp [*]
  have e3 : (if j = u then (if i = v then din M a else 0) else 0)
      = #{y | (j = u ∧ i = v) ∧ M y a = true} := by
    unfold din; split_ifs with h h' <;> simp [*]
  rw [e1, e2, e3]
  refine (card_le_card fun y hy => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have := key y (mem_filter.1 hy).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  tauto

/-- the conflicts `M` replace at least as many conflicts with the window -/
lemma dg_cut {G : SimpleGraph (I × L)} {W : Finset I} {u v : I} {huv : u ≠ v} {M : Lk} {s t : I}
    (hs : s ∈ W) (ht : t ∈ W) (h1 : ∀ a, dout M a ≤ dout (cf G u s) a)
    (h2 : ∀ c, din M c ≤ dout (cf G v t) c) (i : I) (a : L) :
    dg (cut G W u v huv M) univ i a ≤ dg G univ i a := by
  unfold dg
  refine (sum_le_sum fun j _ => dout_cut i j a).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]
  have sp : ∑ j, dout (cf G i j) a = ∑ j, (if j ∈ W then 0 else dout (cf G i j) a)
      + ∑ j ∈ W, dout (cf G i j) a := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ W), add_comm, filter_mem_eq_inter,
      univ_inter]
    congr 1
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp_all
  rw [sp, add_assoc]
  refine Nat.add_le_add_left ?_ _
  by_cases hu : i = u
  · subst hu
    rw [ite_eq_left rfl, ite_eq_right huv, add_zero]
    exact (h1 a).trans (one_le G a hs)
  · by_cases hv : i = v
    · subst hv
      rw [ite_eq_right hu, ite_eq_left rfl, zero_add]
      exact (h2 a).trans (one_le G a ht)
    · rw [ite_eq_right hu, ite_eq_right hv]; exact Nat.zero_le _

/-- **there are no seven successive rows with exactly two neighbours each** -/
theorem MinimalIn.no_seven (h : MinimalIn q G) (r : ℕ → I)
    (inj : ∀ i j, 1 ≤ i → i < j → j ≤ 7 → r i ≠ r j) :
    ¬ ∀ i, 1 ≤ i → i ≤ 7 → r (i - 1) ≠ r (i + 1) ∧
      ∀ j, (Thick.rowsOf G).Adj (r i) j ↔ j = r (i - 1) ∨ j = r (i + 1) := by
  intro nb
  have S := h.sys
  have inj' : ∀ i j, 1 ≤ i → i ≤ 7 → 1 ≤ j → j ≤ 7 → r i = r j → i = j := fun i j i1 i7 j1 j7 e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (inj i j i1 h j7), h, absurd e.symm (inj j i j1 h i7)]
  have ed : ∀ i, 1 ≤ i → i ≤ 7 → ∀ j a b, cf G (r i) j a b = true → j = r (i - 1) ∨ j = r (i + 1) :=
    fun i i1 i7 j a b e => ((nb i i1 i7).2 j).1 ⟨fun h' => S.rows _ a b (by
      have := cf_true e; rwa [← h'] at this), a, b, cf_true e⟩
  set H : ℕ → Lk := fun i => cf G (r i) (r (i + 1)) with hH
  have dn : ∀ t x, din (H t) x = dout (cf G (r (t + 1)) (r t)) x := fun t x => din_cf G _ _ x
  -- all conflicts of the seven rows
  have all : ∀ i, i < 7 → ∀ x, dg G univ (r (i + 1)) x = din (H i) x + dout (H (i + 1)) x := by
    intro i hi x
    have n := nb (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at n
    rw [dn]
    have := sum_pair (f := fun j => dout (cf G (r (i + 1)) j) x) n.1
    rw [← this]
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    rw [dout_eq_zero]
    intro y
    cases hy : cf G (r (i + 1)) j x y with
    | false => rfl
    | true => exact absurd (by simpa using ed (i + 1) (by omega) (by omega) j x y hy) hj
  have run : Run 7 H := by
    refine ⟨fun i hi => ?_, fun i _ a => ?_, fun i _ a => ?_, fun i hi x => ?_, fun i _ a a' b b' ha hb => ?_,
      fun i i1 hi a b hab ha hb => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | i1
      · obtain ⟨-, a, b, e⟩ := ((nb 1 le_rfl (by omega)).2 (r 0)).2 (Or.inl rfl)
        exact ⟨b, a, by simpa [hH, cf] using e.symm⟩
      · obtain ⟨-, a, b, e⟩ := ((nb i i1 hi).2 (r (i + 1))).2 (Or.inr rfl)
        exact ⟨a, b, by simpa [hH, cf] using e⟩
    · exact (one_le G a (mem_univ _)).trans (S.deg _ a)
    · rw [dn]; exact (one_le G a (mem_univ _)).trans (S.deg _ a)
    · rw [← all i hi]; exact S.deg _ x
    · rintro ⟨h1, h2, h3, h4⟩
      exact h.no_K22 ha hb ⟨cf_true h1, cf_true h2, cf_true h3, cf_true h4⟩
    · have ha' : dg G univ (r i) a = 1 := by
        have := all (i - 1) (by omega) a
        rw [Nat.sub_add_cancel i1] at this
        rw [this]; exact ha
      have hb' : dg G univ (r (i + 1)) b = 1 := by rw [all i hi]; exact hb
      have := h.saturated (((nb i i1 hi.le).2 _).2 (Or.inr rfl)) ha' hb'
      rw [show H i a b = true by simpa [hH, cf] using this] at hab
      cases hab
  obtain ⟨i, k, M, k1, k6, hik, R⟩ := run7 run
  -- a closed cycle of seven rows
  have open7 : r 0 ≠ r 7 := by
    intro e07
    have a10 : (Thick.rowsOf G).Adj (r 1) (r 0) := ((nb 1 le_rfl (by omega)).2 _).2 (Or.inl rfl)
    have e81 : r 1 = r 8 := by
      rw [e07] at a10
      refine (((nb 7 (by omega) le_rfl).2 _).1 a10.symm).resolve_left fun e => ?_
      have := inj' 1 6 le_rfl (by omega) (by omega) (by omega) e
      omega
    -- there are no other rows
    have cl : ∀ x, ∃ m, 1 ≤ m ∧ m ≤ 7 ∧ r m = x := by
      intro x
      obtain ⟨p⟩ := h.connected.preconnected (r 7) x
      have key : ∀ {y z : I} (p : (Thick.rowsOf G).Walk y z), (∃ m, 1 ≤ m ∧ m ≤ 7 ∧ r m = y) →
          ∃ m, 1 ≤ m ∧ m ≤ 7 ∧ r m = z := by
        intro y z p
        induction p with
        | nil => exact id
        | cons hyz _ ih =>
          rintro ⟨m, m1, m7, rfl⟩
          refine ih ?_
          rcases ((nb m m1 m7).2 _).1 hyz with e | e
          · rcases m1.eq_or_lt with rfl | m1
            · exact ⟨7, by omega, le_rfl, by rw [e]; exact e07.symm⟩
            · exact ⟨m - 1, by omega, by omega, e.symm⟩
          · rcases m7.eq_or_lt with rfl | m7
            · exact ⟨1, le_rfl, by omega, by rw [e]; exact e81⟩
            · exact ⟨m + 1, by omega, by omega, e.symm⟩
      exact key p ⟨7, by omega, le_rfl, rfl⟩
    have ne16 : r 1 ≠ r 6 := inj 1 6 le_rfl (by omega) (by omega)
    have hV : V 6 H := by
      refine ⟨fun i hi => run.ne i (by omega), fun i hi => run.deg i (by omega), fun a => ?_⟩
      rw [dn]
      change dout (cf G (r 0) (r 1)) a + dout (cf G (r 7) (r 6)) a ≤ 2
      rw [e07]
      exact (two_le G a (mem_univ _) (mem_univ _) ne16).trans (S.deg _ a)
    set q : Fin 6 → I := fun j => r (j + 1) with hq
    have q7 : ∀ j, q j ≠ r 7 := fun j => inj _ _ (by omega) (by omega) le_rfl
    have qA : ∀ j, q j ∈ univ.erase (r 7) := fun j => mem_erase.2 ⟨q7 j, mem_univ _⟩
    have E : En q (univ.erase (r 7)) := by
      refine ⟨fun s t e => Fin.ext ?_, qA, fun x hx => ?_⟩
      · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega
      · obtain ⟨m, m1, m7, rfl⟩ := cl x
        have : m ≠ 7 := by rintro rfl; exact (mem_erase.1 hx).1 rfl
        exact ⟨⟨m - 1, by omega⟩, by change r (m - 1 + 1) = r m; congr 1; omega⟩
    have iu : insert (r 7) (univ.erase (r 7)) = (univ : Finset I) := insert_erase (mem_univ _)
    have R : RL G q (univ.erase (r 7)) (r 7) := by
      refine RL.of_RC (H := H) (by omega) E (notMem_erase _ _) (all_cycles 6 (by omega) H hV)
        (fun j hj a b e => ?_) (fun j hj a b e => Or.inl ?_) (fun s t hst a b e => ?_) S.rows
        (fun j j0 j6 a b => ?_) (fun s t hst a b => ?_) (fun j a ha => ?_) (fun a ha => ?_)
      · change cf G (r 0) (r 1) a b = true
        rw [e07]
        have : q j = r 1 := by change r (j + 1) = r 1; rw [hj]
        rwa [this] at e
      · change cf G (r 6) (r 7) a b = true
        have : q j = r 6 := by change r (j + 1) = r 6; rw [hj]
        rwa [this] at e
      · change cf G (r (s + 1)) (r (s + 1 + 1)) a b = true
        have : q t = r (s + 1 + 1) := by change r (t + 1) = _; rw [hst]
        rwa [this] at e
      · cases hx : cf G (r 7) (q j) a b with
        | false => rfl
        | true =>
          rcases ed 7 (by omega) le_rfl _ a b hx with e | e
          · have := inj' _ 6 (by omega) (by omega) (by omega) (by omega) e; omega
          · have := inj' _ 1 (by omega) (by omega) (by omega) (by omega) (e.trans e81.symm); omega
      · cases hx : cf G (q s) (q t) a b with
        | false => rfl
        | true =>
          rcases ed (s + 1) (by omega) (by omega) _ a b hx with e | e
          · rw [Nat.add_sub_cancel] at e
            by_cases s0 : (s : ℕ) = 0
            · rw [s0, e07] at e; exact absurd e (q7 t)
            · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega
          · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega
      · rw [iu, mem_hosts] at ha
        have h1 := all j (by omega) a
        change dg G univ (r (j + 1)) a = 0 at ha
        rw [ha] at h1
        rw [mem_hst_iff]
        unfold ps
        rw [Nat.add_sub_cancel]
        exact ⟨by omega, by omega⟩
      · rw [mem_Dr, dn] at ha
        rw [mem_Dt]
        change 2 ≤ dout (cf G (r 0) (r 1)) a + dout (cf G (r 7) (r 6)) a at ha
        rw [e07] at ha
        exact ha.trans (two_le G a (qA 0) (qA 5) ne16)
    refine h.none ((strong_iff G).2 (SL.union S (B := univ) (C := {r 7}) (c := r 7) (by simp) (by simp)
      (fun x hx hxc => absurd (mem_singleton.1 hx) hxc) (h.part S (i := r 1) ?_ (beta_sub G _)) (R.move E (en_sub _))))
    rw [mem_singleton]
    exact inj 1 7 le_rfl (by omega) le_rfl
  -- the ends are not among the seven rows
  have e0 : ∀ m, 1 ≤ m → m ≤ 7 → r 0 ≠ r m := by
    intro m m1 m7 e
    -- `r 1` is a neighbour of `r m`
    have h1 : r 1 = r (m - 1) ∨ r 1 = r (m + 1) := by
      have : (Thick.rowsOf G).Adj (r 1) (r 0) := ((nb 1 le_rfl (by omega)).2 _).2 (Or.inl rfl)
      rw [e] at this
      exact ((nb m m1 m7).2 _).1 this.symm
    rcases h1 with h1 | h1
    · rcases Nat.lt_or_ge 1 m with hm | hm
      · have := inj' 1 (m - 1) le_rfl (by omega) (by omega) (by omega) h1
        exact (nb 1 le_rfl (by omega)).1 (by rw [e]; congr 1; omega)
      · obtain rfl : m = 1 := by omega
        have : (Thick.rowsOf G).Adj (r 1) (r 0) := ((nb 1 le_rfl (by omega)).2 _).2 (Or.inl rfl)
        rw [e] at this; exact this.ne rfl
    · rcases m7.eq_or_lt with rfl | hm
      · exact open7 e
      · have := inj' 1 (m + 1) le_rfl (by omega) (by omega) (by omega) h1
        omega
  have e8 : ∀ m, 1 ≤ m → m ≤ 7 → r 8 ≠ r m := by
    intro m m1 m7 e
    have h7 : (Thick.rowsOf G).Adj (r 7) (r 8) := ((nb 7 (by omega) le_rfl).2 _).2 (Or.inr rfl)
    have h1 : r 7 = r (m - 1) ∨ r 7 = r (m + 1) := by
      have := h7
      rw [e] at this
      exact ((nb m m1 m7).2 _).1 this.symm
    rcases h1 with h1 | h1
    · rcases Nat.lt_or_ge 1 m with hm | hm
      · have := inj' 7 (m - 1) (by omega) le_rfl (by omega) (by omega) h1
        omega
      · obtain rfl : m = 1 := by omega
        exact open7 h1.symm
    · rcases m7.eq_or_lt with rfl | hm
      · rw [e] at h7; exact h7.ne rfl
      · have := inj' 7 (m + 1) (by omega) le_rfl (by omega) (by omega) h1
        refine (nb 7 (by omega) le_rfl).1 ?_
        change r 6 = r 8
        rw [e]; congr 1; omega
  -- the window
  set w : Fin k → I := fun t => r (i + t + 1) with hw
  have wi : Function.Injective w := fun s t e => Fin.ext (by
    have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega)
  set W : Finset I := univ.image w with hW
  have mW : ∀ t, w t ∈ W := fun t => mem_image_of_mem _ (mem_univ t)
  have ne_w : ∀ m, m ≤ 8 → (m ≤ i ∨ i + k < m) → ∀ t, w t ≠ r m := by
    intro m m8 hm t e
    rcases Nat.eq_zero_or_pos m with rfl | m1
    · exact e0 _ (by omega) (by omega) e.symm
    · rcases m8.eq_or_lt with rfl | m8
      · exact e8 _ (by omega) (by omega) e.symm
      · have := inj' _ _ (by omega) (by omega) m1 (by omega) e; omega
  have uW : r i ∉ W := fun h' => by
    obtain ⟨t, -, ht⟩ := mem_image.1 h'; exact ne_w i (by omega) (Or.inl le_rfl) t ht
  have vW : r (i + k + 1) ∉ W := fun h' => by
    obtain ⟨t, -, ht⟩ := mem_image.1 h'; exact ne_w _ (by omega) (Or.inr (by omega)) t ht
  have huv : r i ≠ r (i + k + 1) := fun e => by
    rcases Nat.eq_zero_or_pos i with rfl | i1
    · exact e0 _ (by omega) (by omega) e
    · by_cases h8 : i + k + 1 = 8
      · rw [h8] at e; exact e8 i i1 (by omega) e.symm
      · have := inj' _ _ i1 (by omega) (by omega) (by omega) e; omega
  have k0 : 0 < k := k1
  have w0 : w ⟨0, k0⟩ = r (i + 1) := rfl
  have wk : w ⟨k - 1, by omega⟩ = r (i + k) := by
    change r (i + (k - 1) + 1) = _; congr 1; omega
  obtain ⟨-, M1, M2, -⟩ := id R
  have dgc := dg_cut (huv := huv) (M := M) (mW ⟨0, k0⟩) (mW ⟨k - 1, by omega⟩)
    (fun a => by rw [w0]; exact M1 a)
    (fun c => by
      have := M2 c
      beta_reduce at this
      rw [dn] at this
      rw [wk]; exact this)
  have S' : Sys (cut G W (r i) (r (i + k + 1)) huv M) := by
    refine ⟨fun x a b e => ?_, fun x a => (dgc x a).trans (S.deg x a)⟩
    rcases e with ⟨e, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
    exacts [S.rows _ _ _ e, huv (e1.symm.trans e2), huv (e2.symm.trans e1)]
  have uA : r i ∈ univ \ W := mem_sdiff.2 ⟨mem_univ _, uW⟩
  have vA : r (i + k + 1) ∈ univ \ W := mem_sdiff.2 ⟨mem_univ _, vW⟩
  have nW : ∀ j : (univ \ W : Finset I), ∀ t, j.1 ≠ w t := fun j t e =>
    (mem_sdiff.1 j.2).2 (e ▸ mW t)
  -- the neighbours of the rows of the window
  have nbw : ∀ t : Fin k, ∀ j a b, cf G (w t) j a b = true → j = r (i + t) ∨ j = r (i + t + 2) :=
    fun t j a b e => by
      have := ed (i + t + 1) (by omega) (by omega) j a b e
      rwa [Nat.add_sub_cancel] at this
  have inside : ∀ t : Fin k, (t : ℕ) ≠ 0 → r (i + t) ∈ W := fun t ht => by
    have := mW ⟨t - 1, by omega⟩
    have e : w ⟨t - 1, by omega⟩ = r (i + t) := by
      change r (i + (t - 1) + 1) = _; congr 1; omega
    rwa [e] at this
  have inside' : ∀ t : Fin k, (t : ℕ) + 1 ≠ k → r (i + t + 2) ∈ W := fun t ht => by
    have := mW ⟨t + 1, by omega⟩
    have e : w ⟨t + 1, by omega⟩ = r (i + t + 2) := by
      change r (i + (t + 1) + 1) = _; congr 1
    rwa [e] at this
  -- the number of independent cycles does not increase
  have P := h.part S' (A := univ \ W) (i := w ⟨0, k0⟩) (fun h' => (mem_sdiff.1 h').2 (mW _)) (by
    set T' := Thick.rowsOf (sub (cut G W (r i) (r (i + k + 1)) huv M) (univ \ W)) with hT'
    have nA : ∀ {x}, x ∉ W → x ∈ univ \ W := fun hx => mem_sdiff.2 ⟨mem_univ _, hx⟩
    set φ : I → (univ \ W : Finset I) := fun x => if hx : x ∈ W then ⟨r i, uA⟩ else ⟨x, nA hx⟩ with hφ
    have φW : ∀ x, x ∈ W → φ x = ⟨r i, uA⟩ := fun x hx => by simp [hφ, hx]
    have φn : ∀ x (hx : x ∉ W), φ x = ⟨x, nA hx⟩ := fun x hx => by simp [hφ, hx]
    obtain ⟨⟨a₀, c₀, h0⟩, -⟩ := R
    have uv : T'.Adj ⟨r i, uA⟩ ⟨r (i + k + 1), vA⟩ :=
      ⟨fun e => huv (congrArg Subtype.val e), a₀, c₀, Or.inr (Or.inl ⟨rfl, rfl, h0⟩)⟩
    -- an edge that leaves the window
    have leave : ∀ x y, x ∈ W → y ∉ W → (Thick.rowsOf G).Adj x y → φ x = φ y ∨ T'.Adj (φ x) (φ y) := by
      rintro x y hx hy ⟨-, a, b, e⟩
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx
      rw [φW _ hx, φn y hy]
      rcases nbw t y a b (by simpa [cf] using e) with e' | e'
      · by_cases ht : (t : ℕ) = 0
        · refine Or.inl (Subtype.ext ?_)
          change r i = y
          rw [e', ht]; rfl
        · exact absurd (e' ▸ inside t ht) hy
      · by_cases ht : (t : ℕ) + 1 = k
        · right
          have : (⟨y, nA hy⟩ : (univ \ W : Finset I)) = ⟨r (i + k + 1), vA⟩ := Subtype.ext (by
            change y = _
            rw [e']; congr 1; omega)
          rw [this]; exact uv
        · exact absurd (e' ▸ inside' t ht) hy
    set E : Fin k → Sym2 I := fun t => s(r (i + t), w t) with hE
    have ne_u : ∀ t t' : Fin k, r (i + t) = w t' → (t : ℕ) = t' + 1 := fun t t' e => by
      by_cases ht : (t : ℕ) = 0
      · exact absurd (e ▸ mW t') (by rw [ht]; exact uW)
      · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega
    have Ei : Function.Injective E := fun t t' e => by
      rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨e1, e2⟩
      · exact wi e
      · have := ne_u _ _ e1; have := ne_u _ _ e2.symm; omega
    -- the last edge of the window
    have last : (Thick.rowsOf G).Adj (r (i + k)) (r (i + k + 1)) :=
      ((nb (i + k) (by omega) (by omega)).2 _).2 (Or.inr rfl)
    have lastR : s(r (i + k), r (i + k + 1)) ∉ univ.image E := fun h' => by
      obtain ⟨t, -, ht⟩ := mem_image.1 h'
      rcases Sym2.eq_iff.1 ht with ⟨-, e⟩ | ⟨e, -⟩
      · exact vW (e ▸ mW t)
      · by_cases ht : (t : ℕ) = 0
        · rw [ht] at e; exact huv e
        · exact vW (e ▸ inside t ht)
    have wkW : r (i + k) ∈ W := wk ▸ mW _
    refine beta_contract φ (fun x => ⟨x.1, φn x.1 (mem_sdiff.1 x.2).2⟩) (univ.image E) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      exact (((nb (i + t + 1) (by omega) (by omega)).2 _).2 (Or.inl rfl)).symm
    · intro x y hxy
      by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
      · exact Or.inl (by rw [φW x hx, φW y hy])
      · exact leave x y hx hy hxy
      · exact (leave y x hy hx hxy.symm).imp Eq.symm SimpleGraph.Adj.symm
      · obtain ⟨ne, a, b, e⟩ := hxy
        rw [φn x hx, φn y hy]
        exact Or.inr ⟨fun e' => ne (congrArg Subtype.val e'), a, b, Or.inl ⟨e, hx, hy⟩⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨ne, a, b, e⟩
      have hx' := (mem_sdiff.1 hx).2
      have hy' := (mem_sdiff.1 hy).2
      rcases e with ⟨e, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · refine ⟨x, y, ⟨fun e' => ne (Subtype.ext e'), a, b, e⟩, fun h' => ?_, φn x hx', φn y hy'⟩
        obtain ⟨t, -, ht⟩ := mem_image.1 h'
        rcases Sym2.eq_iff.1 ht with ⟨-, e⟩ | ⟨-, e⟩
        · exact hy' (e ▸ mW t)
        · exact hx' (e ▸ mW t)
      · dsimp only at e1 e2
        subst e1 e2
        exact ⟨_, _, last, lastR, φW _ wkW, φn _ hy'⟩
      · dsimp only at e1 e2
        subst e1 e2
        exact ⟨_, _, last.symm, by rw [Sym2.eq_swap]; exact lastR, φn _ hx', φW _ wkW⟩
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
        card_image_of_injective _ Ei, card_sdiff_of_subset (subset_univ W), card_univ,
        card_image_of_injective _ wi, card_univ, Fintype.card_fin]
      omega)
  have fin := SL.window S.rows (G := G) (G' := cut G W (r i) (r (i + k + 1)) huv M)
    (r := fun j : (univ \ W : Finset I) => j.1) (A := univ \ W) (W := W) (w := w) (ju := ⟨_, uA⟩)
    (jv := ⟨_, vA⟩) (H := fun t => H (i + t)) (M := M) (fun j => j.2) R
    (fun t ht => by change cf G (r i) (r (i + t + 1)) = cf G (r (i + 0)) (r (i + 0 + 1)); rw [ht]; rfl)
    (fun t ht => by
      change cf G (r (i + t + 1)) (r (i + k + 1)) = cf G (r (i + k)) (r (i + k + 1))
      rw [show i + (t : ℕ) + 1 = i + k by omega])
    (fun s t hst => by
      change cf G (r (i + s + 1)) (r (i + t + 1)) = cf G (r (i + (s + 1))) (r (i + (s + 1) + 1))
      rw [hst]; rfl)
    (fun s t hst a b => by
      cases hx : cf G (w s) (w t) a b with
      | false => rfl
      | true =>
        rcases nbw s _ a b hx with e | e
        · by_cases hs : (s : ℕ) = 0
          · exact absurd (e ▸ mW t) (by rw [hs]; exact uW)
          · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega
        · have := inj' _ _ (by omega) (by omega) (by omega) (by omega) e; omega)
    (fun j t a b e => by
      rw [cf_symm] at e
      rcases nbw t _ _ _ e with e' | e'
      · by_cases ht : (t : ℕ) = 0
        · refine Or.inl ⟨Subtype.ext ?_, ht⟩
          rw [e', ht]; rfl
        · exact absurd (e' ▸ inside t ht) (mem_sdiff.1 j.2).2
      · by_cases ht : (t : ℕ) + 1 = k
        · refine Or.inr ⟨Subtype.ext ?_, ht⟩
          rw [e']; change r _ = r _; congr 1; omega
        · exact absurd (e' ▸ inside' t ht) (mem_sdiff.1 j.2).2)
    (fun x y a b e => by
      have : (cut G W (r i) (r (i + k + 1)) huv M).Adj (x.1, a) (y.1, b) :=
        Or.inl ⟨cf_true e, (mem_sdiff.1 x.2).2, (mem_sdiff.1 y.2).2⟩
      simpa [cf] using this)
    (fun a b e => by
      have : (cut G W (r i) (r (i + k + 1)) huv M).Adj (r i, a) (r (i + k + 1), b) :=
        Or.inr (Or.inl ⟨rfl, rfl, e⟩)
      simpa [cf] using this)
    (fun j a ha => by
      rw [mem_hosts] at ha ⊢
      have e : (univ \ W) ∪ W = univ := sdiff_union_of_subset (subset_univ W)
      rw [e] at ha
      have h1 := dgc j.1 a
      have h2 := dg_mono (cut G W (r i) (r (i + k + 1)) huv M) (subset_univ (univ \ W)) j.1 a
      omega)
    (fun t a ha => by
      have e : (univ \ W) ∪ W = univ := sdiff_union_of_subset (subset_univ W)
      rw [mem_hosts, e] at ha
      have h1 := all (i + t) (by omega) a
      rw [mem_hst_iff]
      unfold ps
      rw [Nat.add_sub_cancel]
      change dg G univ (r (i + t + 1)) a = 0 at ha
      rw [ha] at h1
      refine ⟨?_, ?_⟩
      · omega
      · rw [← add_assoc]; omega)
    P
  refine h.none ((strong_iff G).2 ?_)
  rw [sdiff_union_of_subset (subset_univ W)] at fin
  refine fin.move ⟨Sum.elim_injective.2 ⟨Subtype.val_injective, wi, nW⟩, fun _ => mem_univ _,
    fun x _ => ?_⟩ ⟨Function.injective_id, fun _ => mem_univ _, fun x _ => ⟨x, rfl⟩⟩
  by_cases hx : x ∈ W
  · obtain ⟨t, -, ht⟩ := mem_image.1 hx; exact ⟨.inr t, ht⟩
  · exact ⟨.inl ⟨x, mem_sdiff.2 ⟨mem_univ _, hx⟩⟩, rfl⟩

/-! ### Existence -/

/-- If some system in the class has no strong law, then there is a minimal one. -/
theorem exists_minimalIn (down : ∀ x y, x ≤ y → q y → q x) {n : ℕ}
    {G : SimpleGraph (Fin n × Fin (2 * 2))} (mem : q (beta (Thick.rowsOf G)))
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (none : ¬ ∃ P, Strong G P) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m × Fin (2 * 2))), MinimalIn q G' := by
  set Bad : (m : ℕ) → Set (SimpleGraph (Fin m × Fin (2 * 2))) := fun m => {G |
    q (beta (Thick.rowsOf G)) ∧ (∀ i a b, ¬ G.Adj (i, a) (i, b)) ∧
    (∀ v, (G.neighborSet v).ncard ≤ 2) ∧ ¬ ∃ P, Strong G P} with hB
  have ex : ∃ m, (Bad m).Nonempty := ⟨n, G, mem, rows, deg, none⟩
  obtain ⟨G₁, g1, gm⟩ := (Set.toFinite (Bad (Nat.find ex))).exists_maximal (Nat.find_spec ex)
  refine ⟨_, G₁, down, g1.1, g1.2.1, g1.2.2.1, g1.2.2.2, fun m hm G' h1 h2 h0 => ?_,
    fun G' hlt hr h1 h2 => ?_⟩
  · rw [Fintype.card_fin] at hm
    by_contra h3
    exact Nat.find_min ex hm ⟨G', h0, h1, h2, h3⟩
  · by_contra h3
    exact absurd (gm (y := G') ⟨by rw [hr]; exact g1.1, h1, h2, h3⟩ hlt.le) (not_le_of_gt hlt)

/-- `G` has no strong law, but all systems with fewer rows have one, and so have all systems with the
same rows and more conflicts. -/
structure Minimal (G : SimpleGraph (I × Fin (2 * 2))) : Prop where
  rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)
  deg : ∀ v, (G.neighborSet v).ncard ≤ 2
  none : ¬ ∃ P, Strong G P
  fewer : ∀ m < Fintype.card I, ∀ G' : SimpleGraph (Fin m × Fin (2 * 2)),
    (∀ i a b, ¬ G'.Adj (i, a) (i, b)) → (∀ v, (G'.neighborSet v).ncard ≤ 2) → ∃ P, Strong G' P
  more : ∀ G' : SimpleGraph (I × Fin (2 * 2)), G < G' →
    (∀ i a b, ¬ G'.Adj (i, a) (i, b)) → (∀ v, (G'.neighborSet v).ncard ≤ 2) → ∃ P, Strong G' P

lemma Minimal.minimalIn (h : Minimal G) : MinimalIn (fun _ => True) G :=
  ⟨fun _ _ _ h => h, trivial, h.rows, h.deg, h.none, fun m hm G' h1 h2 _ => h.fewer m hm G' h1 h2,
    fun G' h0 _ h1 h2 => h.more G' h0 h1 h2⟩

/-- If some system has no strong law, then there is a minimal one. -/
theorem exists_minimal {n : ℕ} {G : SimpleGraph (Fin n × Fin (2 * 2))}
    (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) (deg : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (none : ¬ ∃ P, Strong G P) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m × Fin (2 * 2))), Minimal G' := by
  set Bad : (m : ℕ) → Set (SimpleGraph (Fin m × Fin (2 * 2))) := fun m => {G |
    (∀ i a b, ¬ G.Adj (i, a) (i, b)) ∧ (∀ v, (G.neighborSet v).ncard ≤ 2) ∧ ¬ ∃ P, Strong G P} with hB
  have ex : ∃ m, (Bad m).Nonempty := ⟨n, G, rows, deg, none⟩
  obtain ⟨G₁, g1, gm⟩ := (Set.toFinite (Bad (Nat.find ex))).exists_maximal (Nat.find_spec ex)
  refine ⟨_, G₁, g1.1, g1.2.1, g1.2.2, fun m hm G' h1 h2 => ?_, fun G' hlt h1 h2 => ?_⟩
  · rw [Fintype.card_fin] at hm
    by_contra h3
    exact Nat.find_min ex hm ⟨G', h1, h2, h3⟩
  · by_contra h3
    exact absurd (gm (y := G') ⟨h1, h2, h3⟩ hlt.le) (not_le_of_gt hlt)

/-- **Theorem 6.1, part 3.** Let `G` have no strong law, while all systems with fewer rows
and all with the same rows and more conflicts have one. Then the row graph is connected, a part with
at least two rows that shares only one row with the rest is not a cactus, every row has two
neighbours, no link contains a `K₂₂`, and there are no seven successive rows with exactly two
neighbours each. -/
theorem minimal_structure (h : Minimal G) :
    (Thick.rowsOf G).Connected ∧
    (∀ (B C : Finset I) (c : I), B ∪ C = univ → B ∩ C = {c} →
      (∀ i ∈ B, i ≠ c → ∀ j ∈ C, j ≠ c → ∀ a b, ¬ G.Adj (i, a) (j, b)) → 2 ≤ B.card →
      ¬ IsCactus (Thick.rowsOf (sub G B))) ∧
    (∀ i, ∃ j j', j ≠ j' ∧ (Thick.rowsOf G).Adj i j ∧ (Thick.rowsOf G).Adj i j') ∧
    (∀ (i j : I) (a a' b b' : Fin 4), a ≠ a' → b ≠ b' → ¬ (G.Adj (i, a) (j, b) ∧
      G.Adj (i, a) (j, b') ∧ G.Adj (i, a') (j, b) ∧ G.Adj (i, a') (j, b'))) ∧
    ∀ r : ℕ → I, (∀ i j, 1 ≤ i → i < j → j ≤ 7 → r i ≠ r j) →
      ¬ ∀ i, 1 ≤ i → i ≤ 7 → r (i - 1) ≠ r (i + 1) ∧
        ∀ j, (Thick.rowsOf G).Adj (r i) j ↔ j = r (i - 1) ∨ j = r (i + 1) :=
  have h := h.minimalIn
  ⟨h.connected, fun _ _ _ h1 h2 h3 h4 => h.block h1 h2 h3 h4, h.two_neighbors,
    fun _ _ _ _ _ _ ha hb => h.no_K22 ha hb, h.no_seven⟩

end
end Cactus

#print axioms Cactus.exists_minimal
#print axioms Cactus.minimal_structure
