module

public import ShortRows.Union

/-!
# Descending stages when some labels are heavy

Only the labels outside a set `H` are known to have few conflicts. A stage of the descent installs
no label of `H`. Its marks replace all old labels outside `H`, up to a number of rows that depends
on the size of `H`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] [Fintype V] {row : V → R} {adj : V → V → Prop} {r : ℕ}

/-- One stage. A row with a label of `H` keeps its label or gets a label outside `H`. -/
theorem Joint.stage_light (hJ : Joint row adj r) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {H : Finset V}
    (degree : ∀ v ∉ H, (#{w | adj v w} : ℝ) ≤ (1 - c) * r) {h : ℝ} (hH : #H ≤ h * r)
    {Y₀ : Finset V} (hY : Full row adj Y₀) {P : Finset V} {x : ℝ}
    (hP : ¬ Certified row adj (Hᶜ ∪ Y₀) Y₀ ((Y₀ ∩ H).image row) (2 * Fintype.card R)
      (x * (c * r)) P) :
    ∃ Y, Full row adj Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧ Y ∩ H ⊆ Y₀ ∩ H ∧
      (#(Y.filter fun v ↦ v ∉ H ∧ v ∉ P) : ℝ) ≤ h / c + x := by
  set S := (Y₀ ∩ H).image row with hS
  set P' := P ∪ Y₀.filter (row · ∈ S) with hP'
  set M := P' ∩ (Hᶜ ∪ Y₀) with hM
  have hold : ∀ t ∈ Y₀, row t ∈ S → t ∈ H := by
    intro t ht hs
    obtain ⟨u, hu, e⟩ := mem_image.mp hs
    rw [← (hY.1 u (mem_inter.mp hu).1 t ht).2 e]
    exact (mem_inter.mp hu).2
  have hMH : ∀ v ∈ M, v ∈ H → v ∈ Y₀ := fun v hv hvH ↦
    (mem_union.mp (mem_inter.mp hv).2).resolve_left fun h ↦ mem_compl.mp h hvH
  have h₀ : Allowed row adj univ M Y₀ Y₀ :=
    ⟨hY.1, fun _ _ ↦ mem_univ _, fun _ h ↦ .inr h, fun t ht ↦ ⟨t, ht, rfl⟩⟩
  obtain ⟨T, l, hs⟩ := exists_stuck hJ.symm hJ.ne h₀
  have hsu : Stuck row adj univ (M ∩ univ) Y₀ T l := by rwa [inter_univ]
  have hlab := hs.allowed.labels
  have hfull : ∀ s, ∃ t ∈ T, row t = s := fun s ↦ by
    obtain ⟨t, ht, rfl⟩ := hY.2 s
    exact hs.allowed.kept t ht
  refine ⟨T, ⟨hs.allowed.part, hfull⟩, fun v hv ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · rcases hlab v hv with h | h
    · exact (mem_union.mp (mem_inter.mp h).1).imp_right fun h ↦ (mem_filter.mp h).1
    · exact .inr h
  · obtain ⟨hvT, hvH⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(hlab v hvT).elim (hMH v · hvH) id, hvH⟩
  set O := openRows row univ M T with hOdef
  have hOS : O ⊆ Sᶜ := fun s hs' ↦ mem_compl.mpr fun hsS ↦ by
    obtain ⟨t, ht, rfl⟩ := hfull s
    have htM := (mem_openRows.mp hs').2 t ht rfl
    have htY := (hlab t ht).resolve_left htM
    exact htM (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨htY, hsS⟩),
      mem_union_right _ htY⟩)
  by_contra! hcon
  have hO : h / c + x < #O := by
    have h1 := hsu.card_unmarked_le
    rw [inter_univ] at h1
    refine hcon.trans_le (Nat.cast_le.mpr ((card_le_card fun v hv ↦ ?_).trans h1))
    obtain ⟨hvT, hvH, hvP⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hvT, fun hvM ↦ ?_⟩
    have := mem_filter.mp ((mem_union.mp (mem_inter.mp hvM).1).resolve_left hvP)
    exact hvH (hold v this.1 this.2)
  refine hP (hs.certified_known hJ.symm subset_union_left Subset.rfl hOS
    hs.two_mul_card_blockers ?_)
  have h1 := hJ.coverage hsu (D := (1 - c) * r) fun t ht hO' ↦ degree t fun htH ↦ by
    rw [inter_univ] at hO'
    exact mem_compl.mp (hOS hO') (mem_image_of_mem row (mem_inter.mpr ⟨ht, htH⟩))
  rw [inter_univ, ← hOdef] at h1
  have h2 : (#(Y₀.filter fun t ↦ row t ∈ O) : ℝ) ≤ #O := by
    exact_mod_cast card_le_card_of_injOn row (fun t ht ↦ (mem_filter.mp ht).2)
      fun s hs t ht e ↦ (hY.1 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
  have h3 : (#(uncovered row adj univ Y₀ O (blockers adj T l) l.toFinset) : ℝ) ≤
      #(uncovered row adj (Hᶜ ∪ Y₀) Y₀ O (blockers adj T l) l.toFinset) + #H := by
    have : uncovered row adj univ Y₀ O (blockers adj T l) l.toFinset ⊆
        uncovered row adj (Hᶜ ∪ Y₀) Y₀ O (blockers adj T l) l.toFinset ∪ H := fun v hv ↦ by
      by_cases hvH : v ∈ H
      · exact mem_union_right _ hvH
      · exact mem_union_left _ (mem_uncovered.mpr
          ⟨mem_union_left _ (mem_compl.mpr hvH), (mem_uncovered.mp hv).2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have hr := hJ.r_pos
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hc1) hr.le)
  have h5 := mul_le_mul_of_nonneg_right hO.le (mul_pos hc hr).le
  have h6 : (h / c + x) * (c * r) = h * r + x * (c * r) := by field_simp
  linarith

/-- **All stages succeed with the product of their probabilities**, where the stages keep a property
`Q` of independent transversals. -/
theorem descend_keeping {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) {b : ℝ} {N : ℕ}
    {Q : Finset V → Prop} (hQ : ∀ Y, Q Y → Full row adj Y)
    (hstep : ∀ j < N, ∀ Y₀, Q Y₀ → 1 - (3 / 8 : ℝ) ^ (j + 2) ≤ ∑ P : Finset V, prob (p j) P *
      (if ∃ Y, Q Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧
        (#(Y.filter (· ∉ P)) : ℝ) ≤ b + (Fintype.card R : ℝ) / 2 ^ (j + 1) then 1 else 0)) :
    ∀ m ≤ N, ∀ Y₀, Q Y₀ → 1 - ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) ≤
      mean p fun ω : Fin m → Finset V ↦ if Descended row adj ∅ b Y₀ m ω then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ Y₀ hY
    have : ∀ ω : Fin 0 → Finset V, Descended row adj ∅ b Y₀ 0 ω :=
      fun ω ↦ ⟨Y₀, hQ Y₀ hY, fun v hv ↦ .inl hv, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    simp [mean, this]
  | succ m ih =>
    intro hm Y₀ hY
    set S := ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) with hS
    have hS1 : S ≤ 9 / 40 := sum_stage_fail m
    have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ by positivity
    have hf0 : (0 : ℝ) ≤ (3 / 8) ^ (m + 2) := by positivity
    rw [sum_range_succ]
    refine le_trans (by nlinarith) (mul_le_mean_succ h0 h1 (s := 1 - S) (by linarith)
      (hstep m (by omega) Y₀ hY) fun P ⟨Y₁, hY₁, hsub, hfew⟩ ↦ ?_)
    refine (ih (by omega) Y₁ hY₁).trans (mean_mono h0 h1 fun ω ↦ indicator_mono fun hω ↦ ?_)
    obtain ⟨Y, hYf, hYsub, hYfew⟩ := hω
    refine ⟨Y, hYf, fun v hv ↦ mem_or_mem_snoc hsub (hYsub v hv), fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (Nat.cast_le.mpr (card_filter_snoc_le Y P j ω)).trans (hYfew j hj)
    · refine (Nat.cast_le.mpr (card_le_card fun v hv ↦ ?_)).trans hfew
      obtain ⟨hvY, -, hv⟩ := mem_filter.mp hv
      have hvP : v ∉ P := by simpa using hv (Fin.last j) (by simp)
      rcases hYsub v hvY with hv1 | ⟨i, hi⟩
      · exact mem_filter.mpr ⟨hv1, hvP⟩
      · exact absurd hi (by simpa using hv i.castSucc (by simp))

end ShortRows
