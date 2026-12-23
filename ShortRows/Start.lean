module

public import ShortRows.Certificate

/-!
# Rows that are too short, and the first transversal

`Short row adj d κ` collects the hypotheses: rows of at most `2 d` labels, `2 d (n - 1) + κ` labels
in all, at most `d` conflicts at each label. A first independent transversal is found with three
sets of marks; the second one only has to mark one of at least `κ` labels.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] [Fintype V] {row : V → R} {adj : V → V → Prop}

/-- Rows of at most `2 d` labels with `2 d (n - 1) + κ` labels in all and conflicts of degree at
most `d` between them. -/
structure Short (row : V → R) (adj : V → V → Prop) (d κ : ℕ) : Prop where
  symm : ∀ u v, adj u v → adj v u
  ne : ∀ u v, adj u v → row u ≠ row v
  degree : ∀ v, #{u | adj v u} ≤ d
  size : ∀ r, #{v | row v = r} ≤ 2 * d
  total : Fintype.card V + 2 * d = 2 * d * Fintype.card R + κ
  hd : 0 < d
  hκ : 0 < κ

variable {d κ : ℕ}

theorem Short.card_le (h : Short row adj d κ) [Nonempty R] :
    Fintype.card V ≤ 2 * d * Fintype.card R := by
  have := card_le_mul_card_image_of_maps_to (s := (univ : Finset V)) (t := (univ : Finset R))
    (f := row) (fun _ _ ↦ mem_univ _) (2 * d) fun r _ ↦ h.size r
  simpa using this

theorem Short.div_le_two (h : Short row adj d κ) [Nonempty R] : (κ : ℝ) / d ≤ 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.hd
  rw [div_le_iff₀ hd]
  have h2 := h.total
  have h3 := h.card_le
  exact_mod_cast (by omega : κ ≤ 2 * d)

/-- Any `s` rows have at least `2 d (s - 1) + κ` labels. -/
theorem Short.le_card_rows (h : Short row adj d κ) (S : Finset R) :
    2 * d * #S + κ ≤ #{v | row v ∈ S} + 2 * d := by
  have h1 : #{v | row v ∈ Sᶜ} ≤ 2 * d * #Sᶜ :=
    card_le_mul_card_image_of_maps_to (f := row) (fun v hv ↦ (mem_filter.mp hv).2) (2 * d)
      fun r _ ↦ (card_le_card fun v hv ↦ by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.2).trans (h.size r)
  have h2 : #{v | row v ∈ S} + #{v | row v ∈ Sᶜ} = Fintype.card V := by
    simp only [mem_compl]
    exact card_filter_add_card_filter_not (s := (univ : Finset V)) fun v ↦ row v ∈ S
  have h3 : #S + #Sᶜ = Fintype.card R := card_add_card_compl S
  have h4 := h.total
  rw [← h3, mul_add] at h4
  omega

/-- **The first transversal.** If the first marks `P` have no large certificate, they contain an
independent transversal, or there are at least `κ` labels `W` such that, for each `u ∈ W`, further
marks `Q` without a large certificate complete `P` and `u` to one. -/
theorem Short.first (h : Short row adj d κ) {P : Finset V}
    (hP : ¬ Certified row adj univ ∅ ∅ (2 * Fintype.card R) (d / 2) P) :
    (∃ Y, Full row adj Y ∧ Y ⊆ P) ∨ ∃ W : Finset V, κ ≤ #W ∧ ∀ u ∈ W, ∃ G : Finset V,
      ∀ Q, ¬ Certified row adj G ∅ ∅ (2 * Fintype.card R) (d / 2) Q →
        ∃ Y, Full row adj Y ∧ ∀ v ∈ Y, v ∈ P ∨ v = u ∨ v ∈ Q := by
  obtain ⟨T, l, hs⟩ := exists_stuck h.symm h.ne (allowed_empty (adj := adj) univ (P ∩ univ))
  set O := openRows row univ (P ∩ univ) T with hO
  set B := blockers adj T l with hB
  have hTP : ∀ t ∈ T, t ∈ P := fun t ht ↦
    (mem_inter.mp ((hs.allowed.labels t ht).resolve_right (notMem_empty _))).1
  rcases eq_empty_or_nonempty O with hO0 | hO1
  · exact .inl ⟨T, ⟨hs.allowed.part, fun r ↦ exists_of_openRows_eq_empty hO0 (mem_univ r)⟩, hTP⟩
  right
  set W := uncovered row adj univ ∅ O B l.toFinset with hW
  set S := reached row adj O T l with hS
  have hSc : #S = #O + #B := hs.card_reached
  have hAB : #l.toFinset ≤ #B := hs.card_centers_le
  have hWd : 2 * #W < d := by
    by_contra hcon
    refine hP (hs.certified h.symm hs.two_mul_card_blockers ?_)
    rw [div_le_iff₀ two_pos]
    have : (d : ℝ) ≤ 2 * #W := by exact_mod_cast not_lt.mp hcon
    linarith
  have hcov := card_le_card_uncovered (row := row) h.symm h.degree univ ∅ O B l.toFinset
  have hrows := h.le_card_rows S
  have hcov' : #{v | row v ∈ S} ≤ #W + d * (#B + #l.toFinset) := by
    simpa [hS, reached] using hcov
  have hOpos := hO1.card_pos
  have hO2 : #O = 1 := by
    by_contra hne
    have h2 : 2 ≤ #O := by omega
    have := h.hd
    have h3 : d * (#B + #l.toFinset) ≤ d * (2 * #B) := Nat.mul_le_mul_left d (by omega)
    rw [hSc] at hrows
    nlinarith
  have hBA : #B ≤ #l.toFinset := by
    by_contra hne
    have h3 : d * (#B + #l.toFinset) + d ≤ d * (2 * #B) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d (by omega)
    rw [hSc, hO2] at hrows
    nlinarith
  have hκW : κ ≤ #W := by
    have h3 : d * (#B + #l.toFinset) ≤ d * (2 * #B) := Nat.mul_le_mul_left d (by omega)
    rw [hSc, hO2] at hrows
    nlinarith
  refine ⟨W, hκW, fun u hu ↦ ?_⟩
  obtain ⟨r, hr⟩ := card_eq_one.mp hO2
  obtain ⟨X, hX, hXr, hXl⟩ := close hr h.symm h.ne hs.allowed.part (fun t ht e ↦ by
    have hrO : r ∈ O := by rw [hr]; exact mem_singleton_self r
    exact (mem_openRows.mp hrO).2 t ht e (mem_inter.mpr ⟨hTP t ht, mem_univ t⟩))
    hs.centers (hs.one_blocker hBA) (hs.fits hu)
  -- the labels of `X` are blockers, centers or `u`
  have hXrow : ∀ x ∈ X, row x ∈ S := fun x hx ↦ by
    rw [hS, ← hXr]; exact mem_image_of_mem _ hx
  have hXU : X ⊆ insert u (B ∪ l.toFinset) := by
    intro x hx
    rcases hXl x hx with rfl | hxT | hxl
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_union_left _ ?_)
      rcases mem_union.mp (hXrow x hx) with hxO | hxB
      · exact absurd (mem_inter.mpr ⟨hTP x hxT, mem_univ x⟩) ((mem_openRows.mp hxO).2 x hxT rfl)
      · obtain ⟨b, hb, e⟩ := mem_image.mp hxB
        rwa [← (hs.allowed.part b (mem_blockers.mp hb).1 x hxT).2 e]
    · exact mem_insert_of_mem (mem_union_right _ (List.mem_toFinset.mpr hxl))
  set Z : Finset V := {v | row v ∉ S ∧ ∃ x ∈ X, adj x v} with hZ
  have hZc : #Z + #{v | row v ∈ S} ≤ #W + d * (2 * #B) + d := by
    have hsub : Z ∪ ({v | row v ∈ S} : Finset V) ⊆ W ∪
        (insert u (B ∪ l.toFinset)).biUnion fun x ↦ univ.filter (adj x) := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨-, x, hx, e⟩ := (mem_filter.mp hv).2
        exact mem_union_right _ (mem_biUnion.mpr ⟨x, hXU hx, by simpa using e⟩)
      · by_cases hvW : v ∈ W
        · exact mem_union_left _ hvW
        refine mem_union_right _ ?_
        have hvS : row v ∈ O ∪ B.image row := (mem_filter.mp hv).2
        have : ∃ x ∈ B ∪ l.toFinset, adj x v := by
          by_contra hcon
          push Not at hcon
          exact hvW (mem_uncovered.mpr ⟨mem_univ _, hvS, fun t ht ↦ absurd ht (notMem_empty _),
            fun b hb e ↦ hcon b (mem_union_left _ hb) (h.symm _ _ e),
            fun a ha e ↦ hcon a (mem_union_right _ ha) (h.symm _ _ e)⟩)
        obtain ⟨x, hx, e⟩ := this
        exact mem_biUnion.mpr ⟨x, mem_insert_of_mem hx, by simpa using e⟩
    have hdisj : Disjoint Z ({v | row v ∈ S} : Finset V) := by
      rw [disjoint_left]
      exact fun v h1 h2 ↦ (mem_filter.mp h1).2.1 (mem_filter.mp h2).2
    rw [← card_union_of_disjoint hdisj]
    have h1 : #((insert u (B ∪ l.toFinset)).biUnion fun x ↦ univ.filter (adj x))
        ≤ d * (2 * #B + 1) := by
      refine (card_biUnion_le_card_mul _ _ d fun x _ ↦ h.degree x).trans ?_
      rw [mul_comm]
      refine Nat.mul_le_mul_left d ((card_insert_le _ _).trans ?_)
      have := card_union_le B l.toFinset
      omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by rw [mul_add, mul_one] at h1; omega
  -- the other rows
  refine ⟨({v | row v ∉ S ∧ ∀ x ∈ X, ¬ adj x v} : Finset V), fun Q hQ ↦ ?_⟩
  set G : Finset V := {v | row v ∉ S ∧ ∀ x ∈ X, ¬ adj x v} with hG
  obtain ⟨T', l', hs'⟩ := exists_stuck h.symm h.ne (allowed_empty (adj := adj) Sᶜ (Q ∩ G))
  set O' := openRows row Sᶜ (Q ∩ G) T' with hO'
  set B' := blockers adj T' l' with hB'
  have hTG : ∀ t ∈ T', t ∈ Q ∩ G := fun t ht ↦
    (hs'.allowed.labels t ht).resolve_right (notMem_empty _)
  have hO0' : O' = ∅ := by
    by_contra hne
    have hpos := (ne_empty_iff_nonempty.mp hne).card_pos
    set S' := reached row adj O' T' l' with hS'
    have hSc' : #S' = #O' + #B' := hs'.card_reached
    have hdis : Disjoint S S' := by
      rw [disjoint_right]
      exact fun r hr ↦ mem_compl.mp (hs'.allowed.reached_subset _ hr)
    have hAB' : #l'.toFinset ≤ #B' := hs'.card_centers_le
    have hrows' := h.le_card_rows (S ∪ S')
    rw [card_union_of_disjoint hdis] at hrows'
    have hsplit : #{v | row v ∈ S ∪ S'} ≤ #{v | row v ∈ S} + #{v | row v ∈ S'} := by
      refine (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
      simpa using hv
    have hcov2 := card_le_card_uncovered (row := row) h.symm h.degree G ∅ O' B' l'.toFinset
    have hcov2' : #(G.filter fun v ↦ row v ∈ S') ≤
        #(uncovered row adj G ∅ O' B' l'.toFinset) + d * (#B' + #l'.toFinset) := by
      simpa [hS', reached] using hcov2
    have hGS : #{v | row v ∈ S'} ≤ #(G.filter fun v ↦ row v ∈ S') + #Z := by
      refine (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
      have hv' := (mem_filter.mp hv).2
      have hvS : row v ∉ S := disjoint_right.mp hdis hv'
      by_cases hx : ∃ x ∈ X, adj x v
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hvS, hx⟩)
      · push Not at hx
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvS, hx⟩, hv'⟩)
    have hlarge : d ≤ 2 * #(uncovered row adj G ∅ O' B' l'.toFinset) := by
      have h3 : d * (#B' + #l'.toFinset) ≤ d * (2 * #B') := Nat.mul_le_mul_left d (by omega)
      have h4 : d ≤ d * #O' := Nat.le_mul_of_pos_right d hpos
      rw [hSc, hSc', hO2] at hrows'
      nlinarith
    refine hQ (hs'.certified h.symm hs'.two_mul_card_blockers ?_)
    rw [div_le_iff₀ two_pos]
    have : (d : ℝ) ≤ 2 * #(uncovered row adj G ∅ O' B' l'.toFinset) := by exact_mod_cast hlarge
    linarith
  refine ⟨X ∪ T', ⟨?_, fun r ↦ ?_⟩, ?_⟩
  · have hcross : ∀ x ∈ X, ∀ t ∈ T', ¬ adj x t ∧ row x ≠ row t := by
      intro x hx t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.mp (mem_inter.mp (hTG t ht)).2
      exact ⟨h2 x hx, fun e ↦ h1 (e ▸ hXrow x hx)⟩
    intro a ha b hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hX a ha b hb
    · exact ⟨(hcross a ha b hb).1, fun e ↦ absurd e (hcross a ha b hb).2⟩
    · exact ⟨fun e ↦ (hcross b hb a ha).1 (h.symm _ _ e),
        fun e ↦ absurd e.symm (hcross b hb a ha).2⟩
    · exact hs'.allowed.part a ha b hb
  · by_cases hrS : r ∈ S
    · rw [hS, ← hXr] at hrS
      obtain ⟨x, hx, e⟩ := mem_image.mp hrS
      exact ⟨x, mem_union_left _ hx, e⟩
    · obtain ⟨t, ht, e⟩ := exists_of_openRows_eq_empty hO0' (mem_compl.mpr hrS)
      exact ⟨t, mem_union_right _ ht, e⟩
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · rcases hXl v hv with e | hvT | hvl
      · exact .inr (.inl e)
      · exact .inl (hTP v hvT)
      · exact .inl (mem_inter.mp (hs.center_mem hvl)).1
    · exact .inr (.inr (mem_inter.mp (hTG v hv)).1)

/-- **One descending stage.** Marks without a large certificate change an independent transversal
into one with few labels that are not marked. -/
theorem Short.stage (h : Short row adj d κ) {Y₀ : Finset V} (hY : Full row adj Y₀) {P : Finset V}
    {x : ℝ} (hP : ¬ Certified row adj univ Y₀ ∅ (2 * Fintype.card R) (x * d) P) :
    ∃ Y, Full row adj Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧ (#(Y.filter (· ∉ P)) : ℝ) ≤ 2 + x := by
  have h₀ : Allowed row adj univ (P ∩ univ) Y₀ Y₀ :=
    ⟨hY.1, fun _ _ ↦ mem_univ _, fun _ h ↦ .inr h, fun t ht ↦ ⟨t, ht, rfl⟩⟩
  obtain ⟨T, l, hs⟩ := exists_stuck h.symm h.ne h₀
  set O := openRows row univ (P ∩ univ) T with hO
  set B := blockers adj T l with hB
  refine ⟨T, ⟨hs.allowed.part, fun r ↦ ?_⟩, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hY.2 r
    exact hs.allowed.kept t ht
  · simpa using hs.allowed.labels v hv
  have hcard : #(T.filter (· ∉ P)) ≤ #O := hs.card_unmarked_le
  by_contra hcon
  push Not at hcon
  have hO2 : 2 + x < #O := hcon.trans_le (by exact_mod_cast hcard)
  refine hP (hs.certified h.symm hs.two_mul_card_blockers ?_)
  have hSc : #(reached row adj O T l) = #O + #B := hs.card_reached
  have hAB : #l.toFinset ≤ #B := hs.card_centers_le
  have hrows := h.le_card_rows (reached row adj O T l)
  have hcov := card_le_card_uncovered (row := row) h.symm h.degree univ Y₀ O B l.toFinset
  have hold : #(Y₀.filter fun t ↦ row t ∈ O) ≤ #O :=
    card_le_card_of_injOn row (fun t ht ↦ (mem_filter.mp ht).2)
      fun s hs t ht e ↦ (hY.1 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
  have h3 : d * (#(Y₀.filter fun t ↦ row t ∈ O) + #B + #l.toFinset) ≤ d * (#O + 2 * #B) :=
    Nat.mul_le_mul_left d (by omega)
  have h4 : d * #O ≤ #(uncovered row adj univ Y₀ O B l.toFinset) + 2 * d := by
    rw [hSc] at hrows
    have hrc : #{v | row v ∈ reached row adj O T l} = #{v | row v ∈ O ∪ B.image row} := rfl
    rw [hrc] at hrows
    nlinarith
  have h5 : (d : ℝ) * #O ≤ #(uncovered row adj univ Y₀ O B l.toFinset) + 2 * d := by
    exact_mod_cast h4
  have h6 : (0 : ℝ) < d := by exact_mod_cast h.hd
  nlinarith

end ShortRows
