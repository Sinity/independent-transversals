import CacGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Counting rows with two neighbours

In a connected graph with all degrees at least two that is not a cactus and has no seven successive
vertices of degree two, `|V| ≤ 20 (|E| - |V|)`.
-/

namespace Cactus
open SimpleGraph Finset

variable {V : Type*}

/-- a set of vertices that is closed under adjacency -/
lemma closed_all {T : SimpleGraph V} (hc : T.Connected) {S : Set V} {v : V} (hv : v ∈ S)
    (h : ∀ x ∈ S, ∀ y, T.Adj x y → y ∈ S) (w : V) : w ∈ S := by
  obtain ⟨p⟩ := hc.preconnected v w
  induction p with
  | nil => exact hv
  | cons e _ ih => exact ih (h _ hv _ e)

/-- seven successive vertices of degree two -/
def Seven (T : SimpleGraph V) (r : ℕ → V) : Prop := ∀ i, 1 ≤ i → i ≤ 7 → r (i - 1) ≠ r (i + 1) ∧
  ∀ j, T.Adj (r i) j ↔ j = r (i - 1) ∨ j = r (i + 1)

/-- successive vertices of degree two are different, if some vertex has another degree -/
lemma Seven.inj {T : SimpleGraph V} (hc : T.Connected) {r : ℕ → V} (h : Seven T r) {x : V}
    (hx : ∀ a b, ∃ c, T.Adj x c ∧ c ≠ a ∧ c ≠ b) :
    ∀ d, 0 < d → ∀ i, 1 ≤ i → i + d ≤ 7 → r i ≠ r (i + d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro d0 i i1 i7 e
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | d3
  · have : T.Adj (r i) (r (i + 1)) := ((h i i1 (by omega)).2 _).2 (Or.inr rfl)
    rw [← e] at this; exact this.ne rfl
  · exact (h (i + 1) (by omega) (by omega)).1 e
  -- the vertices `r i, …, r (i+d-1)` are a closed cycle
  have h1 : r (i + d - 1) = r (i - 1) := by
    have : T.Adj (r i) (r (i + d - 1)) := by
      rw [e]; exact ((h (i + d) (by omega) i7).2 _).2 (Or.inl rfl)
    refine (((h i i1 (by omega)).2 _).1 this).resolve_right fun h' => ?_
    refine IH (d - 2) (by omega) (by omega) (i + 1) (by omega) (by omega) ?_
    rw [← h']; congr 1; omega
  have := closed_all hc (S := {v | ∃ m, i ≤ m ∧ m < i + d ∧ v = r m}) (v := r i)
    ⟨i, le_rfl, by omega, rfl⟩ (by
      rintro _ ⟨m, m1, m2, rfl⟩ y hy
      rcases ((h m (by omega) (by omega)).2 _).1 hy with h' | h'
      · rcases m1.eq_or_lt with rfl | m1
        · exact ⟨i + d - 1, by omega, by omega, h'.trans h1.symm⟩
        · exact ⟨m - 1, by omega, by omega, h'⟩
      · by_cases h2 : m + 1 = i + d
        · exact ⟨i, le_rfl, by omega, by rw [h', h2, e]⟩
        · exact ⟨m + 1, by omega, by omega, h'⟩) x
  obtain ⟨m, m1, m2, rfl⟩ := this
  obtain ⟨c, c1, c2, c3⟩ := hx (r (m - 1)) (r (m + 1))
  exact (((h m (by omega) (by omega)).2 _).1 c1).elim c2 c3

/-- the next vertex after `a`, `b` -/
noncomputable def oth (T : SimpleGraph V) (a b : V) : V := by
  classical exact if h : ∃ c, T.Adj b c ∧ c ≠ a then h.choose else a

lemma oth_spec {T : SimpleGraph V} {a b : V} (h : ∃ c, T.Adj b c ∧ c ≠ a) : T.Adj b (oth T a b) ∧ oth T a b ≠ a := by
  unfold oth; rw [dite_eq_left h]; exact h.choose_spec

/-- one step along the graph -/
noncomputable def stp (T : SimpleGraph V) (d : V × V) : V × V := (d.2, oth T d.1 d.2)

variable [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

/-- a connected graph with all degrees two is a cactus -/
lemma cactus_of_two (hc : T.Connected) (h : ∀ v, T.degree v = 2) : IsCactus T := by
  intro u v p q _ hq e he _ e' he'
  -- all edges are on `q`
  have key : ∀ x ∈ q.support, ∀ y, T.Adj x y → s(x, y) ∈ q.edges := by
    intro x hx y hxy
    have h1 := hq.ncard_neighborSet_toSubgraph_eq_two hx
    have h2 : (T.neighborSet x).ncard = 2 := by
      rw [← h x, ← T.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have h3 : q.toSubgraph.neighborSet x = T.neighborSet x :=
      Set.eq_of_subset_of_ncard_le (q.toSubgraph.neighborSet_subset x) (by rw [h1, h2])
        (Set.toFinite _)
    have h4 : y ∈ q.toSubgraph.neighborSet x := by rw [h3]; exact hxy
    rwa [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph] at h4
  have all : ∀ w, w ∈ q.support := closed_all hc (S := {w | w ∈ q.support}) q.start_mem_support
    fun x hx y hxy => q.snd_mem_support_of_mem_edges (key x hx y hxy)
  induction e' with
  | _ x y => exact key x (all x) y (p.adj_of_mem_edges he')

variable {T}

omit [DecidableEq V] in
lemma two_iff {b : V} (hb : T.degree b = 2) {a : V} (ha : T.Adj b a) :
    ∀ j, T.Adj b j ↔ j = a ∨ j = oth T a b := by
  classical
  have ex : ∃ c, T.Adj b c ∧ c ≠ a := by
    by_contra hn
    push Not at hn
    have : T.neighborFinset b ⊆ {a} := fun c hc => mem_singleton.2 (hn c ((T.mem_neighborFinset b c).1 hc))
    have := card_le_card this
    rw [card_neighborFinset_eq_degree, hb, card_singleton] at this
    omega
  obtain ⟨h1, h2⟩ := oth_spec ex
  have e : ({a, oth T a b} : Finset V) = T.neighborFinset b := by
    refine eq_of_subset_of_card_le (fun c hc => ?_) (by
      rw [card_neighborFinset_eq_degree, hb, card_pair h2.symm])
    rw [T.mem_neighborFinset]
    rcases mem_insert.1 hc with rfl | hc
    · exact ha
    · rw [mem_singleton.1 hc]; exact h1
  intro j
  rw [← T.mem_neighborFinset, ← e, mem_insert, mem_singleton]

omit [DecidableEq V] in
lemma stp_adj {d : V × V} (hd : T.Adj d.1 d.2) (h : T.degree d.2 = 2) :
    T.Adj (stp T d).1 (stp T d).2 ∧ oth T d.1 d.2 ≠ d.1 := by
  have := (two_iff h hd.symm (oth T d.1 d.2)).2 (Or.inr rfl)
  refine ⟨this, fun e => ?_⟩
  have h1 : T.neighborFinset d.2 ⊆ {d.1} := fun c hc => by
    have := (two_iff h hd.symm c).1 ((T.mem_neighborFinset _ _).1 hc)
    rw [e, or_self] at this
    exact mem_singleton.2 this
  have := card_le_card h1
  rw [card_neighborFinset_eq_degree, h, card_singleton] at this
  omega

omit [DecidableEq V] in
lemma stp_inj {d d' : V × V} (hd : T.Adj d.1 d.2) (h : T.degree d.2 = 2) (hd' : T.Adj d'.1 d'.2)
    (h' : T.degree d'.2 = 2) (e : stp T d = stp T d') : d = d' := by
  obtain ⟨a, b⟩ := d
  obtain ⟨a', b'⟩ := d'
  obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 e
  dsimp only [stp] at *
  have h1 := (two_iff h hd.symm a').1 hd'.symm
  rcases h1 with h1 | h1
  · rw [h1]
  · exact absurd (e2.symm.trans h1.symm) (stp_adj (d := (a', b)) hd' h).2

omit [DecidableEq V] in
/-- after at most six steps there is a vertex of degree at least three -/
lemma reach (hc : T.Connected) (h2 : ∀ v, 2 ≤ T.degree v) {x : V} (hx : 3 ≤ T.degree x)
    (no7 : ∀ r : ℕ → V, (∀ i j, 1 ≤ i → i < j → j ≤ 7 → r i ≠ r j) → ¬ Seven T r) {d : V × V}
    (hd : T.Adj d.1 d.2) (h : T.degree d.1 = 2) : ∃ t < 6, T.degree ((stp T)^[t] d).2 ≠ 2 := by
  classical
  by_contra hn
  push Not at hn
  have ad : ∀ t ≤ 6, T.Adj ((stp T)^[t] d).1 ((stp T)^[t] d).2 := by
    intro t
    induction t with
    | zero => exact fun _ => hd
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      exact (stp_adj (ih (by omega)) (hn t (by omega))).1
  set r : ℕ → V := fun i => match i with
    | 0 => oth T d.2 d.1
    | i + 1 => ((stp T)^[i] d).1 with hr
  have r2 : ∀ t, r (t + 2) = ((stp T)^[t] d).2 := fun t => by
    change ((stp T)^[t + 1] d).1 = _
    rw [Function.iterate_succ_apply']; rfl
  have S : Seven T r := by
    intro i i1 i7
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | i2
    · have h1 := two_iff h hd
      refine ⟨(stp_adj (d := (d.2, d.1)) hd.symm h).2, fun j => ?_⟩
      exact (h1 j).trans or_comm
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
      have h1 := ad t (by omega)
      have h3 := hn t (by omega)
      have e1 : r (t + 2 - 1) = ((stp T)^[t] d).1 := rfl
      have e2 : r (t + 2 + 1) = oth T ((stp T)^[t] d).1 ((stp T)^[t] d).2 := by
        rw [show t + 2 + 1 = (t + 1) + 2 by omega, r2, Function.iterate_succ_apply']; rfl
      rw [e1, e2, r2]
      exact ⟨(stp_adj h1 h3).2.symm, two_iff h3 h1.symm⟩
  refine no7 r (fun i j i1 ij j7 => ?_) S
  have := S.inj hc (x := x) (fun a b => ?_) (j - i) (by omega) i i1 (by omega)
  · rwa [Nat.add_sub_cancel' ij.le] at this
  · by_contra hn
    push Not at hn
    have h1 : T.neighborFinset x ⊆ {a, b} := fun c hc => by
      rw [T.mem_neighborFinset] at hc
      by_cases ha : c = a
      · simp [ha]
      · simp [hn c hc ha]
    have := (card_le_card h1).trans card_le_two
    rw [card_neighborFinset_eq_degree] at this
    omega

/-- **the count** -/
theorem count (hc : T.Connected) (h2 : ∀ v, 2 ≤ T.degree v) {x : V} (hx : 3 ≤ T.degree x)
    (no7 : ∀ r : ℕ → V, (∀ i j, 1 ≤ i → i < j → j ≤ 7 → r i ≠ r j) → ¬ Seven T r) :
    21 * Fintype.card V ≤ 20 * #T.edgeFinset := by
  set Y : Finset V := {v | T.degree v = 2} with hY
  set X : Finset V := {v | T.degree v ≠ 2} with hX
  have cXY : #Y + #X = Fintype.card V := card_filter_add_card_filter_not _
  have sm : ∑ v ∈ Y, T.degree v + ∑ v ∈ X, T.degree v = 2 * #T.edgeFinset := by
    rw [← T.sum_degrees_eq_twice_card_edges]; exact sum_filter_add_sum_filter_not _ _ _
  have sY : ∑ v ∈ Y, T.degree v = 2 * #Y := by
    rw [sum_congr rfl fun v hv => (mem_filter.1 hv).2, sum_const, smul_eq_mul, mul_comm]
  have sX : 3 * #X ≤ ∑ v ∈ X, T.degree v := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => by
      have := h2 v; have := (mem_filter.1 hv).2; omega
  -- the two directions at every vertex of degree two
  set D : Finset (V × V) := {d | T.Adj d.1 d.2 ∧ T.degree d.1 = 2} with hD
  set E : Finset (V × V) := {d | T.Adj d.1 d.2 ∧ T.degree d.2 ≠ 2} with hE
  have dg : ∀ v, #{w | T.Adj v w} = T.degree v := fun v => by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext w; simp
  have cD : #D = 2 * #Y := by
    rw [← sY, hD, card_filter, Fintype.sum_prod_type, hY, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    split_ifs with h
    · simp only [h, and_true]; exact (dg v).trans h
    · simp [h]
  have cE : #E = ∑ v ∈ X, T.degree v := by
    rw [hE, card_filter, Fintype.sum_prod_type_right, hX, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    split_ifs with h
    · simp only [h, ne_eq, not_false_eq_true, and_true]
      rw [← dg v]; congr 1; ext w; simp [T.adj_comm]
    · simp only [h, and_false, filter_false, card_empty]
  have ex : ∀ d ∈ D, ∃ t < 6, T.degree ((stp T)^[t] d).2 ≠ 2 := fun d hd =>
    reach hc h2 hx no7 (mem_filter.1 hd).2.1 (mem_filter.1 hd).2.2
  -- the first vertex of another degree
  have key : #D ≤ #(E ×ˢ (univ : Finset (Fin 6))) := by
    have ex' : ∀ d : D, ∃ t : Fin 6, T.degree ((stp T)^[t] d.1).2 ≠ 2 ∧
        ∀ s < (t : ℕ), T.degree ((stp T)^[s] d.1).2 = 2 := fun d => by
      have h := ex d.1 d.2
      obtain ⟨h6, h7⟩ := Nat.find_spec h
      exact ⟨⟨Nat.find h, h6⟩, h7, fun s hs => by
        by_contra h'
        exact Nat.find_min h hs ⟨hs.trans h6, h'⟩⟩
    choose f f1 f2 using ex'
    have ad : ∀ d : D, ∀ t ≤ (f d : ℕ), T.Adj ((stp T)^[t] d.1).1 ((stp T)^[t] d.1).2 := by
      intro d t
      induction t with
      | zero => exact fun _ => (mem_filter.1 d.2).2.1
      | succ t ih =>
        intro ht
        rw [Function.iterate_succ_apply']
        exact (stp_adj (ih (by omega)) (f2 d t (by omega))).1
    have inj : ∀ d d' : D, ∀ t, t ≤ (f d : ℕ) → t ≤ (f d' : ℕ) → (stp T)^[t] d.1 = (stp T)^[t] d'.1 →
        d = d' := by
      intro d d' t
      induction t with
      | zero => exact fun _ _ h => Subtype.ext h
      | succ t ih =>
        intro h1 h3 h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih (by omega) (by omega) (stp_inj (ad d t (by omega)) (f2 d t (by omega))
          (ad d' t (by omega)) (f2 d' t (by omega)) h)
    rw [← card_attach (s := D)]
    refine card_le_card_of_injOn (fun d => ((stp T)^[(f d : ℕ)] d.1, f d)) (fun d _ => ?_)
      fun d _ d' _ h => ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ad d _ le_rfl, f1 d⟩, mem_univ _⟩)
    · obtain ⟨h1, h3⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h3
      rw [← h3] at h1
      exact inj d d' _ le_rfl (by rw [h3]) h1
  rw [card_product, card_univ, Fintype.card_fin, cD, cE] at key
  omega

end Cactus
