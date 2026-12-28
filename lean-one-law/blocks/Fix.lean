import ModeC

/-!
# Correction of a density for a given functional

`g` is a function on the words of a block with `E[f g] = 0`. `fx` favours the words with `g > 0`, and
leaves out a small set `D` of words with `g < 0`. If a law with density `ρ` between `(1 - ω) fx` and
`C fx` still has `E[ρ g] < 0`, then `D` can be enlarged (`Adm.step`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd
namespace Sys
variable {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L)

/-- the corrected density before normalisation -/
def bs (f g : (R → L) → ℝ) (s : ℝ) (D : Finset (R → L)) (y : R → L) : ℝ :=
  if f y = 0 then 0 else if 0 < g y then (1 + s) * max (f y) s else
    if f y < s ∨ y ∈ D then 0 else f y

/-- the corrected density -/
def fx (f g : (R → L) → ℝ) (s : ℝ) (D : Finset (R → L)) (y : R → L) : ℝ :=
  1 / S.E (bs f g s D) * bs f g s D y

section
variable {f g : (R → L) → ℝ} {s : ℝ} {D : Finset (R → L)}

lemma bs0 (f0 : ∀ y, 0 ≤ f y) (s0 : 0 < s) (y : R → L) : 0 ≤ bs f g s D y := by
  unfold bs
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by linarith) (le_max_of_le_left (f0 y))
  · exact le_rfl
  · exact f0 y

lemma bs_le (f0 : ∀ y, 0 ≤ f y) (s0 : 0 < s) (y : R → L) : bs f g s D y ≤ (1 + s) * (f y + s) := by
  have h := f0 y
  have h1 : 0 ≤ (1 + s) * (f y + s) := by positivity
  unfold bs
  split_ifs
  · exact h1
  · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by linarith)
  · exact h1
  · nlinarith

lemma bs_ge (f0 : ∀ y, 0 ≤ f y) (s0 : 0 < s) (y : R → L) :
    f y - s - ind (y ∈ D) * f y ≤ bs f g s D y := by
  have h := f0 y
  have h1 := mul_nonneg (ind_nonneg (y ∈ D)) h
  unfold bs
  split_ifs with h2 h3 h4
  · rw [h2] at h1 ⊢; linarith
  · have h5 : f y ≤ max (f y) s := le_max_left _ _
    nlinarith
  · rcases h4 with h4 | h4
    · linarith
    · rw [ind_true h4]; linarith
  · linarith

lemma bs_neg (f0 : ∀ y, 0 ≤ f y) {y : R → L} (h : g y ≤ 0) : bs f g s D y ≤ f y := by
  unfold bs
  split_ifs with h2 h3 h4
  · exact f0 y
  · linarith
  · exact f0 y
  · exact le_rfl

lemma bs_pos (s0 : 0 < s) {y : R → L} (h : 0 < g y) : (1 + s) * f y ≤ bs f g s D y := by
  unfold bs
  split_ifs with h2
  · rw [h2, mul_zero]
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)

lemma bs_or (s0 : 0 < s) (y : R → L) : bs f g s D y = 0 ∨ s ≤ bs f g s D y := by
  unfold bs
  split_ifs with h2 h3 h4
  · exact Or.inl rfl
  · right
    have : s ≤ max (f y) s := le_max_right _ _
    nlinarith
  · exact Or.inl rfl
  · right; push Not at h4; exact h4.1

lemma bs_sup {y : R → L} (h : f y = 0) : bs f g s D y = 0 := by unfold bs; rw [ite_eq_left h]

lemma bs_ne {y : R → L} (hg : g y ≤ 0) (h : bs f g s D y ≠ 0) : bs f g s D y = f y ∧ y ∉ D := by
  unfold bs at h ⊢
  split_ifs at h ⊢ with h2 h3 h4
  · exact absurd rfl h
  · linarith
  · exact absurd rfl h
  · push Not at h4; exact ⟨rfl, h4.2⟩

/-- the sets that may be left out -/
structure Adm (Bl : Finset R) (f g : (R → L) → ℝ) (s : ℝ) (D : Finset (R → L)) : Prop where
  cl : ∀ y y' : R → L, (∀ r ∈ Bl, y r = y' r) → y ∈ D → y' ∈ D
  small : S.E (fun y => ind (y ∈ D) * f y) ≤ s
  ratio : S.E (fun y => ind (y ∈ D) * f y) * S.E (fun y => f y * max (-g y) 0)
    ≤ s * S.E (fun y => ind (y ∈ D) * (f y * max (-g y) 0))

variable {S} in
lemma Adm.empty (Bl : Finset R) (s0 : 0 < s) : S.Adm Bl f g s ∅ := by
  have e : ∀ F : (R → L) → ℝ, S.E (fun y => ind (y ∈ (∅ : Finset (R → L))) * F y) = 0 := fun F => by
    rw [← S.E_const 0]; congr 1; funext y; rw [ind_false (notMem_empty y), zero_mul]
  exact ⟨fun y y' _ h => absurd h (notMem_empty y), by rw [e]; exact s0.le,
    by rw [e, e, zero_mul, mul_zero]⟩

variable {Bl : Finset R}

lemma bs_dep (fd : Dep Bl f) (gd : Dep Bl g) (hD : S.Adm Bl f g s D) : Dep Bl (bs f g s D) :=
  fun y y' h => by
    have e : (y ∈ D) = (y' ∈ D) := propext ⟨hD.cl y y' h, hD.cl y' y fun r hr => (h r hr).symm⟩
    unfold bs
    simp only [fd y y' h, gd y y' h, e]

lemma mass (f0 : ∀ y, 0 ≤ f y) (f1 : S.E f = 1) (s0 : 0 < s) (s1 : s ≤ 1 / 1000)
    (hD : S.Adm Bl f g s D) : 1 - 2 * s ≤ S.E (bs f g s D) ∧ S.E (bs f g s D) ≤ 2 := by
  constructor
  · have h := S.E_mono (bs_ge (g := g) (D := D) f0 s0)
    rw [S.E_sub, S.E_sub, S.E_const, show S.E (fun y => f y) = 1 from f1] at h
    linarith [hD.small]
  · have h := S.E_mono (bs_le (g := g) (D := D) f0 s0)
    rw [S.E_smul, S.E_add, S.E_const, show S.E (fun y => f y) = 1 from f1] at h
    refine h.trans ?_
    nlinarith

/-- properties of the corrected density -/
lemma fx_props {K : ℝ} (f0 : ∀ y, 0 ≤ f y) (f1 : S.E f = 1) (fM : ∀ y, f y ≤ K) (K1 : 1 ≤ K)
    (fd : Dep Bl f) (gd : Dep Bl g) (s0 : 0 < s) (s1 : s ≤ 1 / 1000) (hD : S.Adm Bl f g s D) :
    (∀ y, 0 ≤ S.fx f g s D y) ∧ S.E (S.fx f g s D) = 1 ∧ (∀ y, S.fx f g s D y ≤ 2 * (K + 1)) ∧
    Dep Bl (S.fx f g s D) ∧ (∀ y, S.fx f g s D y = 0 ∨ s / 2 ≤ S.fx f g s D y) ∧
    (∀ T y, S.M T (S.fx f g s D) y ≤ (1 + 4 * s) * (S.M T f y + s)) := by
  obtain ⟨m1, m2⟩ := S.mass f0 f1 s0 s1 hD
  have m0 : 0 < S.E (bs f g s D) := by linarith
  have c1 : 1 / S.E (bs f g s D) * (1 + s) ≤ 1 + 4 * s := by
    rw [one_div_mul_eq_div, div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ 1 + 4 * s)
    nlinarith
  have up : ∀ y, S.fx f g s D y ≤ (1 + 4 * s) * (f y + s) := fun y => by
    have h1 := mul_le_mul_of_nonneg_left (bs_le (g := g) (D := D) f0 s0 y)
      (by positivity : 0 ≤ 1 / S.E (bs f g s D))
    have h2 := mul_le_mul_of_nonneg_right c1 (by linarith [f0 y] : 0 ≤ f y + s)
    unfold fx
    linarith
  refine ⟨fun y => mul_nonneg (by positivity) (bs0 f0 s0 y), ?_, fun y => (up y).trans ?_,
    fun y y' h => ?_, fun y => ?_, fun T y => ?_⟩
  · unfold fx; rw [S.E_smul]; exact one_div_mul_cancel m0.ne'
  · have := fM y; have := f0 y; nlinarith
  · unfold fx; rw [S.bs_dep fd gd hD y y' h]
  · rcases bs_or (f := f) (g := g) (D := D) s0 y with h | h
    · left; unfold fx; rw [h, mul_zero]
    · right; unfold fx
      rw [one_div_mul_eq_div, le_div_iff₀ m0]; nlinarith
  · unfold M
    refine (S.E_mono fun z => up _).trans (le_of_eq ?_)
    rw [S.E_smul, S.E_add, S.E_const]

/-- **One more set can be left out.** -/
theorem Adm.step {ρ : (R → L) → ℝ} {ω₂ C : ℝ} (hD : S.Adm Bl f g s D) (f0 : ∀ y, 0 ≤ f y)
    (f1 : S.E f = 1) (fd : Dep Bl f) (gd : Dep Bl g) (s0 : 0 < s) (s1 : s ≤ 1 / 1000)
    (fg : S.E (fun y => f y * g y) = 0) (ρd : Dep Bl ρ) (ρ1 : S.E ρ = 1) (C1 : 1 ≤ C)
    (hω : ω₂ = s ^ 2 / (4 * C)) (lo : ∀ y, (1 - ω₂ ^ 2) * S.fx f g s D y ≤ ρ y)
    (up : ∀ y, ρ y ≤ C * S.fx f g s D y) (hρ : S.E (fun y => ρ y * g y) < 0) :
    ∃ D', D ⊂ D' ∧ S.Adm Bl f g s D' := by
  obtain ⟨m1, m2⟩ := S.mass f0 f1 s0 s1 hD
  obtain ⟨m, hm⟩ : ∃ m, m = S.E (bs f g s D) := ⟨_, rfl⟩
  rw [← hm] at m1 m2
  have m0 : 0 < m := by linarith
  have C0 : 0 < C := by linarith
  have ω0 : 0 < ω₂ := by rw [hω]; positivity
  have ω1 : ω₂ ≤ s / 8 := by
    rw [hω, div_le_iff₀ (by positivity)]; nlinarith
  have F0 : ∀ y, 0 ≤ S.fx f g s D y := fun y =>
    mul_nonneg (by rw [← hm]; positivity) (bs0 f0 s0 y)
  have eF : ∀ y, m * S.fx f g s D y = bs f g s D y := fun y => by
    unfold fx; rw [← hm, ← mul_assoc, mul_one_div_cancel m0.ne', one_mul]
  have F1 : S.E (S.fx f g s D) = 1 := by
    unfold fx; rw [S.E_smul, ← hm]; exact one_div_mul_cancel m0.ne'
  have Fd : Dep Bl (S.fx f g s D) := fun y y' h => by unfold fx; rw [S.bs_dep fd gd hD y y' h]
  let N : Finset (R → L) := univ.filter fun y => g y < 0 ∧ (1 + ω₂) * S.fx f g s D y < ρ y
  have mN : ∀ y, y ∈ N ↔ g y < 0 ∧ (1 + ω₂) * S.fx f g s D y < ρ y := fun y => by simp [N]
  have hN : ∀ y ∈ N, m * S.fx f g s D y = f y ∧ y ∉ D := fun y hy => by
    obtain ⟨h1, h2⟩ := (mN y).1 hy
    have h3 : bs f g s D y ≠ 0 := fun h => by
      have h4 : S.fx f g s D y = 0 := by unfold fx; rw [h, mul_zero]
      have h5 := up y
      rw [h4] at h2 h5; linarith
    rw [eF]; exact bs_ne h1.le h3
  -- positive and negative part
  obtain ⟨G, hG⟩ : ∃ G, G = S.E (fun y => f y * max (-g y) 0) := ⟨_, rfl⟩
  have split : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have Gp : S.E (fun y => f y * max (g y) 0) = G := by
    have h1 : S.E (fun y => f y * g y) = S.E (fun y => f y * max (g y) 0)
        - S.E (fun y => f y * max (-g y) 0) := by
      rw [← S.E_sub]; congr 1; funext y; rw [← mul_sub, ← split]
    rw [fg, ← hG] at h1; linarith
  have n0 : ∀ y, 0 ≤ max (-g y) 0 := fun y => le_max_right _ _
  have G0 : 0 ≤ G := by rw [hG]; exact S.E0 fun y => mul_nonneg (f0 y) (n0 y)
  obtain ⟨X, hX⟩ : ∃ X, X = S.E (fun y => ind (y ∈ N) * (f y * max (-g y) 0)) := ⟨_, rfl⟩
  -- the positive part gains
  have p1 : (1 - ω₂ ^ 2) * ((1 + s) * G) ≤ m * S.E (fun y => ρ y * max (g y) 0) := by
    rw [← Gp, ← S.E_smul, ← S.E_smul, ← S.E_smul]
    refine S.E_mono fun y => ?_
    rcases le_or_gt (g y) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h.le]
      have h1 := mul_le_mul_of_nonneg_left (lo y) m0.le
      have h2 := bs_pos (f := f) (D := D) s0 h
      rw [← eF] at h2
      have h3 : 0 ≤ 1 - ω₂ ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have h5 := mul_le_mul_of_nonneg_right (h4.trans (by linarith :
        (1 - ω₂ ^ 2) * (m * S.fx f g s D y) ≤ m * ρ y)) h.le
      linarith
  -- the negative part
  have p2 : m * S.E (fun y => ρ y * max (-g y) 0) ≤ (1 + ω₂) * G + C * X := by
    rw [hG, hX, ← S.E_smul, ← S.E_smul, ← S.E_smul, ← S.E_add]
    refine S.E_mono fun y => ?_
    rcases le_or_gt 0 (g y) with h | h
    · rw [max_eq_right (by linarith)]; simp
    · have h1 : m * S.fx f g s D y ≤ f y := by rw [eF]; exact bs_neg f0 h.le
      have h2 := n0 y
      have h3 := f0 y
      by_cases hy : y ∈ N
      · rw [ind_true hy]
        have h4 := mul_le_mul_of_nonneg_left (up y) m0.le
        have h5 := mul_le_mul_of_nonneg_left h1 C0.le
        have h6 := mul_le_mul_of_nonneg_right (h4.trans (by linarith :
          m * (C * S.fx f g s D y) ≤ C * f y)) h2
        have h7 : 0 ≤ (1 + ω₂) * (f y * max (-g y) 0) := by positivity
        linarith
      · rw [ind_false hy]
        have h4 : ρ y ≤ (1 + ω₂) * S.fx f g s D y := by
          by_contra h5; push Not at h5; exact hy ((mN y).2 ⟨h, h5⟩)
        have h5 := mul_le_mul_of_nonneg_left h4 m0.le
        have h6 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + ω₂)
        have h7 := mul_le_mul_of_nonneg_right (h5.trans (by linarith :
          m * ((1 + ω₂) * S.fx f g s D y) ≤ (1 + ω₂) * f y)) h2
        linarith
  have p3 : S.E (fun y => ρ y * max (g y) 0) < S.E (fun y => ρ y * max (-g y) 0) := by
    have h1 : S.E (fun y => ρ y * g y) = S.E (fun y => ρ y * max (g y) 0)
        - S.E (fun y => ρ y * max (-g y) 0) := by
      rw [← S.E_sub]; congr 1; funext y; rw [← mul_sub, ← split]
    linarith
  have p4 : s / 2 * G < C * X := by
    have h1 := mul_lt_mul_of_pos_left p3 m0
    have h2 : (1 + ω₂ + s / 2) * G ≤ (1 - ω₂ ^ 2) * (1 + s) * G := by
      refine mul_le_mul_of_nonneg_right ?_ G0
      have h3 : ω₂ ^ 2 ≤ ω₂ * (s / 8) := by nlinarith
      nlinarith
    linarith
  -- the mass of `N`
  have p5 : ω₂ * S.E (fun y => ind (y ∈ N) * f y) ≤ 2 * ω₂ ^ 2 := by
    have h1 : ω₂ * S.E (fun y => ind (y ∈ N) * f y)
        ≤ S.E (fun y => m * (ρ y - (1 - ω₂ ^ 2) * S.fx f g s D y)) := by
      rw [← S.E_smul]
      refine S.E_mono fun y => ?_
      by_cases hy : y ∈ N
      · rw [ind_true hy, one_mul, ← (hN y hy).1]
        have h2 := ((mN y).1 hy).2
        have h3 := mul_nonneg (sq_nonneg ω₂) (F0 y)
        have h4 := mul_le_mul_of_nonneg_left (by linarith :
          ω₂ * S.fx f g s D y ≤ ρ y - (1 - ω₂ ^ 2) * S.fx f g s D y) m0.le
        linarith
      · rw [ind_false hy, zero_mul, mul_zero]
        exact mul_nonneg m0.le (by linarith [lo y])
    rw [S.E_smul, S.E_sub, S.E_smul, F1, show S.E (fun y => ρ y) = 1 from ρ1] at h1
    have h2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg ω₂)
    linarith
  have p6 : S.E (fun y => ind (y ∈ N) * f y) ≤ 2 * ω₂ := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_left h ω0
    nlinarith
  have hGX : X ≤ G := by
    rw [hG, hX]
    exact S.E_mono fun y => mul_le_of_le_one_left (mul_nonneg (f0 y) (n0 y)) (ind_le_one _)
  have X0 : 0 < X := by
    have : 0 < C * X := lt_of_le_of_lt (by positivity) p4
    exact pos_of_mul_pos_right this C0.le
  have p7 : S.E (fun y => ind (y ∈ N) * f y) * G ≤ s * X := by
    have h1 := mul_le_mul_of_nonneg_right p6 G0
    have h2 : 2 * ω₂ * G = s / C * (s / 2 * G) := by rw [hω]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left p4.le (by positivity : 0 ≤ s / C)
    have h4 : s / C * (C * X) = s * X := by field_simp
    linarith
  -- the union
  have dis : ∀ y, ind (y ∈ D ∪ N) = ind (y ∈ D) + ind (y ∈ N) := fun y => by
    by_cases h : y ∈ N
    · rw [ind_true h, ind_true (mem_union_right _ h), ind_false (hN y h).2, zero_add]
    · rw [ind_false h, add_zero]
      exact ind_congr ⟨fun h1 => (mem_union.1 h1).resolve_right h, fun h1 => mem_union_left _ h1⟩
  have add : ∀ F : (R → L) → ℝ, S.E (fun y => ind (y ∈ D ∪ N) * F y)
      = S.E (fun y => ind (y ∈ D) * F y) + S.E (fun y => ind (y ∈ N) * F y) := fun F => by
    rw [← S.E_add]; congr 1; funext y; rw [dis, add_mul]
  have ratio : S.E (fun y => ind (y ∈ D ∪ N) * f y) * S.E (fun y => f y * max (-g y) 0)
      ≤ s * S.E (fun y => ind (y ∈ D ∪ N) * (f y * max (-g y) 0)) := by
    rw [add, add fun y => f y * max (-g y) 0, ← hX]
    have h1 := hD.ratio
    rw [← hG] at h1 ⊢
    linarith
  refine ⟨D ∪ N, ?_, ⟨fun y y' h hy => ?_, ?_, ratio⟩⟩
  · obtain ⟨y, hy⟩ : N.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have : X = 0 := by
        rw [hX, ← S.E_const 0]; congr 1; funext y
        rw [h, ind_false (notMem_empty y), zero_mul]
      linarith
    exact Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h =>
      (hN y hy).2 (h ▸ mem_union_right _ hy)⟩
  · rcases mem_union.1 hy with h1 | h1
    · exact mem_union_left _ (hD.cl y y' h h1)
    · refine mem_union_right _ ((mN y').2 ?_)
      rw [← gd y y' h, ← Fd y y' h, ← ρd y y' h]; exact (mN y).1 h1
  · have h1 : S.E (fun y => ind (y ∈ D ∪ N) * (f y * max (-g y) 0)) ≤ G := by
      rw [hG]
      exact S.E_mono fun y => mul_le_of_le_one_left (mul_nonneg (f0 y) (n0 y)) (ind_le_one _)
    rw [← hG] at ratio
    have h2 := ratio.trans (mul_le_mul_of_nonneg_left h1 s0.le)
    exact le_of_mul_le_mul_right h2 (by linarith)

end
end Sys
end
end Thick
