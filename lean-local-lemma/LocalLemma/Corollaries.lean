module

public import LocalLemma.Rows
public import Transversals
public import Transversals.Corollaries
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# List colourings and rainbow matchings

Both are independent transversals: the row of a vertex is its list, and the row of a colour is the
set of edges of that colour.
-/

namespace LocalLemma
open Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-! ## List colourings -/

section Lists
variable {V : Type*} [Fintype V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C)

/-- The proper colourings of `H` that give every vertex a colour of its list. -/
noncomputable def listColourings : Finset (V → C) :=
  {f ∈ Fintype.piFinset L | ∀ v w, H.Adj v w → f v ≠ f w}

/-- The same colour at two neighbours. -/
structure ListConflict (v w : V) (a b : C) : Prop where
  adj : H.Adj v w
  eq : a = b

/-- A bound for transversals gives a bound for list colourings with lists of at least `2 * d`
colours, where each colour of a vertex is in the lists of at most `d` neighbours. -/
theorem listColourings_of_bound {d : ℕ} {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card V) × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      (∀ v (j : Fin (Fintype.card V)), j ≠ v.1 → #{x : Fin (2 * d) | G.Adj v (j, x)} ≤ 1) →
      c ≤ transversalCount (Fintype.card V) d G)
    (hL : ∀ v, 2 * d ≤ #(L v)) (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    c ≤ #(listColourings H L) := by
  refine (count_of_rows_sparse (Λ := fun _ : V => C) (fun v w a b => ListConflict H v w a b)
    (fun _ _ _ _ h => ⟨h.adj.symm, h.eq.symm⟩) h L hL (fun v a ha => ?_) fun v a _ w _ => ?_).trans
    (Nat.cast_le.mpr (card_le_card fun f hf => ?_))
  · refine (card_le_card_of_injOn Sigma.fst (fun q hq => ?_) ?_).trans (hd v a ha)
    · obtain ⟨h1, -, h2, h3⟩ := mem_filter.mp (mem_coe.mp hq)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h2, h3 ▸ (mem_sigma.mp h1).2⟩)
    · rintro ⟨w, b⟩ hb ⟨w', b'⟩ hb' hw
      obtain rfl : w = w' := hw
      have h1 := (mem_filter.mp (mem_coe.mp hb)).2.2.2
      have h2 := (mem_filter.mp (mem_coe.mp hb')).2.2.2
      exact Sigma.ext rfl (heq_of_eq (h1.symm.trans h2))
  · refine card_le_one.mpr fun x hx y hy => ?_
    exact (mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2
  · obtain ⟨h1, h2⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨h1, fun v w hvw he => h2 v w hvw.ne ⟨hvw, he⟩⟩

/-- **List colourings.** At least `(d / 20) ^ n` for every `d ≥ 1`. -/
theorem listColourings_uniform [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d) (hL : ∀ v, 2 * d ≤ #(L v))
    (hd : ∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) :
    ((d : ℝ) / 20) ^ Fintype.card V ≤ #(listColourings H L) :=
  listColourings_of_bound H L
    (fun G hG _ => Transversals.uniform_count Fintype.card_pos hd1 G hG) hL hd

/-- **List colourings from long lists.** At least `2 * d ^ n` for all large `d`. -/
theorem exists_listColourings_two_mul_pow : ∃ D : ℕ, ∀ d, D ≤ d →
    ∀ {V : Type*} [Fintype V] [Nonempty V] {C : Type*} (H : SimpleGraph V) (L : V → Finset C),
      (∀ v, 2 * d ≤ #(L v)) → (∀ v, ∀ a ∈ L v, #{w | H.Adj v w ∧ a ∈ L w} ≤ d) →
      2 * d ^ Fintype.card V ≤ #(listColourings H L) := by
  obtain ⟨δ, hδ, h⟩ := Transversals.sparse_count
  obtain ⟨D, hD⟩ := exists_nat_ge (1 / δ)
  refine ⟨D + 1, fun d hd V _ _ C H L hL hdeg => ?_⟩
  have hd' : 1 ≤ δ * d := by
    rw [div_le_iff₀ hδ] at hD
    have : (D : ℝ) ≤ d := by exact_mod_cast (Nat.le_succ D).trans hd
    nlinarith
  refine Nat.cast_le (α := ℝ).mp (listColourings_of_bound H L (fun G hG hrow => ?_) hL hdeg)
  refine Nat.cast_le.mpr (h _ d Fintype.card_pos (by omega) G hG fun v j hj => ?_)
  exact le_trans (by exact_mod_cast hrow v j hj) hd'

end Lists

/-! ## Rainbow matchings -/

section Matchings
variable {V W ι : Type*} [Fintype W] [Fintype ι] (ends : W → Sym2 V) (colour : W → ι)

/-- The choices of one edge of every colour such that no two chosen edges share a vertex. The
multigraph has edge set `W`, and `ends e` are the end vertices of `e`. -/
noncomputable def rainbowMatchings : Finset (ι → W) :=
  {f | (∀ i, colour (f i) = i) ∧ ∀ i j, i ≠ j → ∀ v ∈ ends (f i), v ∉ ends (f j)}

/-- An edge meets at most `2 * (D - 1)` others if every vertex is on at most `D` edges. -/
theorem card_meeting_le {D : ℕ} (hD : ∀ v, #{e | v ∈ ends e} ≤ D) (e : W) :
    #{e' | e' ≠ e ∧ ∃ v ∈ ends e, v ∈ ends e'} ≤ 2 * (D - 1) := by
  have hv : ∀ v ∈ ends e, #(({e' | v ∈ ends e'} : Finset W).erase e) ≤ D - 1 := fun v hv => by
    have he : e ∈ ({e' | v ∈ ends e'} : Finset W) := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [card_erase_of_mem he]
    exact Nat.sub_le_sub_right (hD v) 1
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  refine (card_le_card (t := ({e' | a ∈ ends e'} : Finset W).erase e ∪
    ({e' | b ∈ ends e'} : Finset W).erase e) fun e' he' => ?_).trans
    ((card_union_le _ _).trans ?_)
  · obtain ⟨-, hne, v, h1, h2⟩ := mem_filter.mp he'
    rw [hab, Sym2.mem_iff] at h1
    rcases h1 with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
  · have h1 := hv a (hab ▸ Sym2.mem_mk_left a b)
    have h2 := hv b (hab ▸ Sym2.mem_mk_right a b)
    omega

theorem rainbowMatchings_of_bound {D : ℕ} {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * (2 * (D - 1)))),
      (∀ v, degree G v ≤ 2 * (D - 1)) → c ≤ transversalCount (Fintype.card ι) (2 * (D - 1)) G)
    (hD : ∀ v, #{e | v ∈ ends e} ≤ D) (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    c ≤ #(rainbowMatchings ends colour) := by
  refine (count_of_rows (Λ := fun _ : ι => W) (fun _ _ e e' => ∃ v ∈ ends e, v ∈ ends e')
    (fun _ _ _ _ ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩) h (fun i => {e | colour e = i})
    (fun i => by have := hc i; omega) fun i e he => ?_).trans
    (Nat.cast_le.mpr (card_le_card fun f hf => ?_))
  · have he' : colour e = i := (mem_filter.mp he).2
    refine (card_le_card_of_injOn Sigma.snd (fun q hq => ?_) ?_).trans (card_meeting_le ends hD e)
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp hq)
      have hq' : colour q.2 = q.1 := (mem_filter.mp (mem_sigma.mp h1).2).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
        fun h => h2 (by rw [← hq', h, he']), h3⟩)
    · rintro ⟨j, a⟩ ha ⟨k, b⟩ hb hab
      obtain rfl : a = b := hab
      have h1 : colour a = j :=
        (mem_filter.mp (mem_sigma.mp (mem_filter.mp (mem_coe.mp ha)).1).2).2
      have h2 : colour a = k :=
        (mem_filter.mp (mem_sigma.mp (mem_filter.mp (mem_coe.mp hb)).1).2).2
      rw [← h1, ← h2]
  · obtain ⟨h1, h2⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, fun i j hij v hv hv' => h2 i j hij ⟨v, hv, hv'⟩⟩
    exact (mem_filter.mp (Fintype.mem_piFinset.mp h1 i)).2

/-- **Rainbow matchings.** If every vertex is on at most `D ≥ 2` edges and every colour has at least
`4 * (D - 1)` edges, at least `((D - 1) / 10) ^ n` matchings have one edge of each colour. -/
theorem rainbowMatchings_uniform [Nonempty ι] {D : ℕ} (hD2 : 2 ≤ D)
    (hD : ∀ v, #{e | v ∈ ends e} ≤ D) (hc : ∀ i, 4 * (D - 1) ≤ #{e | colour e = i}) :
    (((D : ℝ) - 1) / 10) ^ Fintype.card ι ≤ #(rainbowMatchings ends colour) := by
  refine rainbowMatchings_of_bound ends colour (fun G hG => ?_) hD hc
  refine le_trans (le_of_eq ?_) (Transversals.uniform_count Fintype.card_pos (by omega) G hG)
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  congr 1
  push_cast
  ring

end Matchings
end LocalLemma
