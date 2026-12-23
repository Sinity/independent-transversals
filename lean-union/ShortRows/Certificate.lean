module

public import ShortRows.Search
public import ShortRows.Marks

/-!
# Certificates of a stuck search

If the search among the marked labels in `G` is stuck, then the open rows `O`, the blockers `B` and
the centers `A` form a certificate: no label of `uncovered` is marked. When rows have on average
nearly `2 d` labels, `uncovered` is large.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} {row : V → R} {adj : V → V → Prop}

/-- The labels of `G` in the rows of `O` and `B` without conflict with `A`, `B` or the labels of
`T₀` in the rows `O`. -/
noncomputable def uncovered (row : V → R) (adj : V → V → Prop) (G T₀ : Finset V) (O : Finset R)
    (B A : Finset V) : Finset V :=
  G.filter fun v ↦ row v ∈ O ∪ B.image row ∧ (∀ t ∈ T₀, row t ∈ O → ¬ adj v t) ∧
    (∀ b ∈ B, ¬ adj v b) ∧ ∀ a ∈ A, ¬ adj v a

theorem mem_uncovered {G T₀ : Finset V} {O : Finset R} {B A : Finset V} {v : V} :
    v ∈ uncovered row adj G T₀ O B A ↔ v ∈ G ∧ row v ∈ O ∪ B.image row ∧
      (∀ t ∈ T₀, row t ∈ O → ¬ adj v t) ∧ (∀ b ∈ B, ¬ adj v b) ∧ ∀ a ∈ A, ¬ adj v a :=
  mem_filter

/-- A certificate with at least `w` uncovered labels, none of them marked. The labels of `T₀` in the
rows `H` count as marked, and these rows are not open. -/
def Certified [Fintype R] (row : V → R) (adj : V → V → Prop) (G T₀ : Finset V) (H : Finset R)
    (m : ℕ) (w : ℝ) (P : Finset V) : Prop :=
  ∃ O : Hᶜ.powerset, ∃ B A, Disjoint A B ∧ Disjoint (A ∪ B) (uncovered row adj G T₀ O B A) ∧
    A ∪ B ⊆ P ∪ T₀.filter (row · ∈ H) ∧ Disjoint P (uncovered row adj G T₀ O B A) ∧
    #A + #B ≤ m ∧ w ≤ #(uncovered row adj G T₀ O B A)

theorem sum_prob_certified_le [Fintype R] [Fintype V] {s : ℝ} (hs : 0 < s)
    (hV : (Fintype.card V : ℝ) ≤ s * Fintype.card R) (G : Finset V) {T₀ : Finset V} {H : Finset R}
    (hT : #(T₀.filter (row · ∈ H)) ≤ #H) {k : ℝ} (hk : 1 ≤ k) (m : ℕ) {w : ℝ} :
    ∑ P : Finset V, prob (rate s k) P * (if Certified row adj G T₀ H m w P then 1 else 0)
      ≤ 2 ^ (Fintype.card R + #H) * Real.exp (2 * Fintype.card R) * k ^ m *
        Real.exp (-(k * w / s)) := by
  have key := sum_prob_certificate_known_le hs hV hk m (w := w) (T₀.filter (row · ∈ H))
    fun O : Hᶜ.powerset ↦ uncovered row adj G T₀ O
  refine le_trans (le_of_eq (sum_congr rfl fun P _ ↦ ?_)) (key.trans ?_)
  · exact congrArg _ (if_congr Iff.rfl rfl rfl)
  · gcongr
    rw [Fintype.card_coe, card_powerset]
    push_cast
    calc (2 : ℝ) ^ #Hᶜ * 4 ^ #(T₀.filter (row · ∈ H)) ≤ 2 ^ #Hᶜ * 4 ^ #H := by gcongr; norm_num
      _ = 2 ^ (#H + #Hᶜ + #H) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_add, pow_add]; ring
      _ = _ := by rw [card_add_card_compl]

theorem sum_prob_certified_le_exp [Fintype R] [Fintype V] {s : ℝ} (hs : 0 < s)
    (hV : (Fintype.card V : ℝ) ≤ s * Fintype.card R) (G T₀ : Finset V) {k : ℝ} (hk : 1 ≤ k)
    (m : ℕ) {w : ℝ} :
    ∑ P : Finset V, prob (rate s k) P * (if Certified row adj G T₀ ∅ m w P then 1 else 0)
      ≤ Real.exp (3 * Fintype.card R) * k ^ m * Real.exp (-(k * w / s)) := by
  refine (sum_prob_certified_le hs hV G (by simp) hk m).trans ?_
  gcongr
  have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ (Fintype.card R + #(∅ : Finset R)) * Real.exp (2 * Fintype.card R)
      ≤ Real.exp 1 ^ Fintype.card R * Real.exp (2 * Fintype.card R) := by
        rw [card_empty, add_zero]; gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- The conflicts of few labels cover few labels. -/
theorem card_le_card_uncovered [Fintype V] {d : ℕ} (symm : ∀ u v, adj u v → adj v u)
    (degree : ∀ v, #{u | adj v u} ≤ d) (G T₀ : Finset V) (O : Finset R)
    (B A : Finset V) : #(G.filter fun v ↦ row v ∈ O ∪ B.image row)
      ≤ #(uncovered row adj G T₀ O B A) + d * (#(T₀.filter fun t ↦ row t ∈ O) + #B + #A) := by
  set X := T₀.filter fun t ↦ row t ∈ O with hX
  have hsub : (G.filter fun v ↦ row v ∈ O ∪ B.image row) ⊆ uncovered row adj G T₀ O B A ∪
      (X ∪ B ∪ A).biUnion fun u ↦ univ.filter (adj u) := by
    intro v hv
    obtain ⟨hG, hr⟩ := mem_filter.mp hv
    by_cases h : ∃ u ∈ X ∪ B ∪ A, adj u v
    · obtain ⟨u, hu, h⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, by simpa using h⟩)
    · push Not at h
      refine mem_union_left _ (mem_uncovered.mpr ⟨hG, hr, fun t ht hO e ↦ ?_, fun b hb e ↦ ?_,
        fun a ha e ↦ ?_⟩)
      · exact h t (by simp [hX, ht, hO]) (symm _ _ e)
      · exact h b (by simp [hb]) (symm _ _ e)
      · exact h a (by simp [ha]) (symm _ _ e)
  have h1 : #((X ∪ B ∪ A).biUnion fun u ↦ univ.filter (adj u)) ≤ d * #(X ∪ B ∪ A) := by
    rw [mul_comm]; exact card_biUnion_le_card_mul _ _ _ fun u _ ↦ degree u
  have h2 : #(X ∪ B ∪ A) ≤ #X + #B + #A :=
    (card_union_le _ _).trans (by have := card_union_le X B; omega)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by gcongr; exact h1.trans (Nat.mul_le_mul_left d h2)

variable {D : Finset R} {G P T₀ T : Finset V} {l : List V}

/-- In a stuck state the old labels of open rows are those of `T` there. -/
theorem Stuck.mem_old (h : Stuck row adj D (P ∩ G) T₀ T l) {t : V} (ht : t ∈ T)
    (hO : row t ∈ openRows row D (P ∩ G) T) : t ∈ T₀ :=
  (h.allowed.labels t ht).resolve_left ((mem_filter.mp hO).2 t ht rfl)

/-- A blocker is not in an open row. -/
theorem Stuck.blocker_row (h : Stuck row adj D (P ∩ G) T₀ T l) {t : V}
    (ht : t ∈ blockers adj T l) : row t ∉ openRows row D (P ∩ G) T := by
  obtain ⟨htT, a, ha, hat⟩ := mem_blockers.mp ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact fun hO ↦ (h.centers i hi).2.2.1 t htT (mem_union_left _ hO) hat

theorem Stuck.blocker_mem (h : Stuck row adj D (P ∩ G) T₀ T l) {t : V}
    (ht : t ∈ blockers adj T l) : t ∈ P ∩ G := by
  by_contra hP
  have htT := (mem_blockers.mp ht).1
  refine h.blocker_row ht (mem_openRows.mpr ⟨h.allowed.rows t htT, fun s hs e ↦ ?_⟩)
  rwa [(h.allowed.part s hs t htT).2 e]

theorem Stuck.center_mem (h : Stuck row adj D (P ∩ G) T₀ T l) {a : V} (ha : a ∈ l) :
    a ∈ P ∩ G := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact (h.centers i hi).1

theorem Stuck.card_centers_le (h : Stuck row adj D (P ∩ G) T₀ T l) :
    #l.toFinset ≤ #(blockers adj T l) :=
  (List.toFinset_card_le l).trans (length_le_card_blockers h.centers h.blocked)

/-- The rows of the open rows and of the blockers. -/
theorem Stuck.card_reached (h : Stuck row adj D (P ∩ G) T₀ T l) :
    #(reached row adj (openRows row D (P ∩ G) T) T l)
      = #(openRows row D (P ∩ G) T) + #(blockers adj T l) := by
  rw [reached, card_union_of_disjoint, card_image_of_injOn]
  · exact fun s hs t ht e ↦ (h.allowed.part s (mem_blockers.mp hs).1 t (mem_blockers.mp ht).1).2 e
  · rw [disjoint_right]
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
    exact h.blocker_row ht

theorem Stuck.fits (h : Stuck row adj D (P ∩ G) T₀ T l) {v : V}
    (hv : v ∈ uncovered row adj G T₀ (openRows row D (P ∩ G) T) (blockers adj T l) l.toFinset) :
    Fits row adj (openRows row D (P ∩ G) T) T l v := by
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.mp hv
  refine ⟨h1, fun t ht hr ↦ ?_, fun a ha ↦ h4 a (List.mem_toFinset.mpr ha)⟩
  rcases mem_union.mp hr with hO | hB
  · exact h2 t (h.mem_old ht hO) hO
  · obtain ⟨b, hb, e⟩ := mem_image.mp hB
    rw [← (h.allowed.part b (mem_blockers.mp hb).1 t ht).2 e]
    exact h3 b hb

/-- **A stuck state gives a certificate.** Here `P'` consists of the marks `P` and of labels of `T₀`
in the rows `H`. -/
theorem Stuck.certified_known [Fintype R] (symm : ∀ u v, adj u v → adj v u) {P' : Finset V}
    {H : Finset R} (hP : P ⊆ P') (hP' : P' ⊆ P ∪ T₀.filter (row · ∈ H))
    (h : Stuck row adj D (P' ∩ G) T₀ T l) (hO : openRows row D (P' ∩ G) T ⊆ Hᶜ) {m : ℕ}
    (hm : 2 * #(blockers adj T l) ≤ m) {w : ℝ}
    (hw : w ≤ #(uncovered row adj G T₀ (openRows row D (P' ∩ G) T) (blockers adj T l)
      l.toFinset)) : Certified row adj G T₀ H m w P := by
  have hA := h.card_centers_le
  refine ⟨⟨openRows row D (P' ∩ G) T, mem_powerset.mpr hO⟩, blockers adj T l, l.toFinset,
    ?_, ?_, ?_, ?_, by omega, hw⟩
  · rw [disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
    obtain ⟨t, ht, hat⟩ := h.blocked i hi
    exact (h.allowed.part _ (mem_blockers.mp hb).1 t ht).1 hat
  · rw [disjoint_left]
    intro v hv hu
    obtain ⟨-, -, -, h3, h4⟩ := mem_filter.mp hu
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      obtain ⟨t, ht, hat⟩ := h.blocked i hi
      exact h3 t (mem_blockers.mpr ⟨ht, _, List.getElem_mem hi, hat⟩) hat
    · obtain ⟨-, a, ha, hat⟩ := mem_blockers.mp hv
      exact h4 a (List.mem_toFinset.mpr ha) (symm _ _ hat)
  · refine (union_subset (fun a ha ↦ ?_) fun b hb ↦ (mem_inter.mp (h.blocker_mem hb)).1).trans hP'
    exact (mem_inter.mp (h.center_mem (List.mem_toFinset.mp ha))).1
  · rw [disjoint_left]
    intro v hv hu
    exact h.stuck v (mem_inter.mpr ⟨hP hv, (mem_filter.mp hu).1⟩) (h.fits hu)

theorem Stuck.certified [Fintype R] (symm : ∀ u v, adj u v → adj v u)
    (h : Stuck row adj D (P ∩ G) T₀ T l) {m : ℕ} (hm : 2 * #(blockers adj T l) ≤ m) {w : ℝ}
    (hw : w ≤ #(uncovered row adj G T₀ (openRows row D (P ∩ G) T) (blockers adj T l)
      l.toFinset)) : Certified row adj G T₀ ∅ m w P :=
  h.certified_known symm Subset.rfl subset_union_left (by simp) hm hw

/-- Each label that is not marked is in an open row. -/
theorem Stuck.card_unmarked_le [Fintype R] [Fintype V]
    (h : Stuck row adj univ (P ∩ univ) T₀ T l) :
    #(T.filter (· ∉ P)) ≤ #(openRows row univ (P ∩ univ) T) := by
  refine card_le_card_of_injOn row (fun t ht ↦ ?_) fun s hs t ht e ↦
    (h.allowed.part s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
  obtain ⟨htT, htP⟩ := mem_filter.mp ht
  refine mem_openRows.mpr ⟨mem_univ _, fun s hs e ↦ ?_⟩
  rw [(h.allowed.part s hs t htT).2 e]
  simpa using htP

/-- With as many centers as blockers, every center has only one blocker. -/
theorem Stuck.one_blocker (h : Stuck row adj D (P ∩ G) T₀ T l)
    (hcard : #(blockers adj T l) ≤ #l.toFinset) (i : ℕ) (hi : i < l.length) (s : V) (hs : s ∈ T)
    (t : V) (ht : t ∈ T) (his : adj l[i] s) (hit : adj l[i] t) : s = t := by
  have hl := h.centers
  choose f hf hfa using h.blocked
  have hsurj : ∀ b ∈ blockers adj T l, ∃ j : Fin l.length, f j j.2 = b := by
    have := surj_on_of_inj_on_of_card_le (s := (univ : Finset (Fin l.length)))
      (t := blockers adj T l) (fun i _ ↦ f i i.2)
      (fun i _ ↦ mem_blockers.mpr ⟨hf _ _, _, List.getElem_mem i.2, hfa _ _⟩)
      (fun i j _ _ e ↦ Fin.ext (hl.unique (hf i i.2) i.2 j.2 (hfa _ _) (e ▸ hfa j j.2)))
      (by simpa using hcard.trans (List.toFinset_card_le l))
    intro b hb
    obtain ⟨j, -, e⟩ := this b hb
    exact ⟨j, e.symm⟩
  have key : ∀ b ∈ T, adj l[i] b → b = f i hi := by
    intro b hb hib
    obtain ⟨j, rfl⟩ := hsurj b (mem_blockers.mpr ⟨hb, _, List.getElem_mem hi, hib⟩)
    have : i = j := hl.unique hb hi j.2 hib (hfa _ _)
    subst this; rfl
  rw [key s hs his, key t ht hit]

end ShortRows
