module

public import Uncontract.Three

/-! # The consequence of Theorem 3 -/

@[expose] public section

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

theorem copies_geomMeans {ι V : Type} [Fintype ι] [Fintype V] (row : V → ι) {d t : ℕ} (hd : 0 < d)
    (ht : 0 < t) {w : V → ℝ} (hw : ∀ x, 0 < w x) :
    geomMeans (fun x : V × Fin t => row x.1) (t * d) (fun x => w x.1) = geomMeans row d w := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hP : 0 ≤ ∏ x, w x := prod_nonneg fun x _ => (hw x).le
  rw [geomMeans_eq _ _ fun x => (hw _).le, geomMeans_eq _ _ fun x => (hw x).le,
    Fintype.prod_prod_type]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [prod_pow, ← Real.rpow_natCast, ← Real.rpow_mul hP]
  congr 1
  push_cast
  field_simp

/-- A system with `Z(G; w)` below twice the geometric means gives one in the surplus case. -/
theorem exists_surplusCase {θ : ℕ → ℝ} {ε ε' : ℝ}
    (hθ : Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0)) (hε : ε < ε')
    {ι V : Type} [Fintype ι] [Fintype V] {row : V → ι} {d : ℕ} {G : SimpleGraph V}
    (hG : IsSystem row d G) (hd : 0 < d) (hn : 3 ≤ Fintype.card ι)
    (hcon : (rowGraph row G).Connected) (hr : ¬ IsNearRing ε' row d G) {w : V → ℝ}
    (hw : ∀ x, 0 < w x) (hlt : Z row d G w < 2 * geomMeans row d w) :
    ∃ (t : ℕ) (G' : SimpleGraph (V × Fin t)), 0 < t ∧
      IsSurplusCase θ ε (fun x : V × Fin t => row x.1) (t * d) G' ∧
      Z (fun x : V × Fin t => row x.1) (t * d) G' (fun x => w x.1) <
        2 * geomMeans (fun x : V × Fin t => row x.1) (t * d) (fun x => w x.1) := by
  set δ := min (ε' - ε) ((2 * geomMeans row d w - Z row d G w) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε' - ε := min_le_left _ _
  have hδ2 : δ ≤ (2 * geomMeans row d w - Z row d G w) / 2 := min_le_right _ _
  obtain ⟨t₀, ht₀⟩ := theoremThree θ δ hθ hδ ι V row d G w hG hn hcon hw
  obtain ⟨G', h1, -, h3, h4, h5, h6⟩ := ht₀ (t₀ + 1) (Nat.le_succ _)
  refine ⟨t₀ + 1, G', Nat.succ_pos _, ⟨h1, h4, h3, ?_⟩, ?_⟩
  · rintro ⟨next, hnext, h⟩
    refine hr ⟨next, hnext, fun i => ?_⟩
    have := (abs_le.1 (h5 i (next i))).2
    have := h i
    linarith
  · rw [copies_geomMeans row hd (Nat.succ_pos _) hw]
    linarith

theorem pos_of_connected {ι V : Type} [Fintype ι] [Fintype V] {row : V → ι} {d : ℕ}
    {G : SimpleGraph V} (hG : IsSystem row d G) (hn : 3 ≤ Fintype.card ι) : 0 < d ∨
      ¬ (rowGraph row G).Connected := by
  by_contra h
  push Not at h
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨x, y, hxy, -, -⟩ := exists_crossing h.2 (S := {a})
    ⟨Set.singleton_nonempty a, b, fun h => hab h.symm⟩
  have := ((Set.ncard_pos (Set.toFinite _)).2 ⟨y, hxy⟩).trans_le (hG.degree x)
  omega

/-- **The consequence of Theorem 3.** -/
theorem consequenceThree : ConsequenceThree := by
  intro θ ε ε' hθ hε
  constructor
  · intro H ι V _ _ row d G hG hn hcon hr
    have hd := (pos_of_connected hG hn).resolve_right (not_not.2 hcon)
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    by_contra h
    have h' : (#(transversals row G) : ℝ) < 2 * (d : ℝ) ^ Fintype.card ι := by
      exact_mod_cast not_le.1 h
    obtain ⟨t, G', ht, h1, h2⟩ := exists_surplusCase hθ hε hG hd hn hcon hr (w := fun _ => 1)
      (fun _ => one_pos) (by
        rw [Z_eq, total_one, geomMeans_one, mul_one, div_lt_iff₀ (by positivity)]; exact h')
    have htd : (0 : ℝ) < ((t * d : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < t * d)
    rw [Z_eq, total_one, geomMeans_one, mul_one, div_lt_iff₀ (by positivity)] at h2
    have h3 := H _ _ _ _ G' (by positivity) hn h1
    exact absurd h2 (not_lt.2 (by exact_mod_cast h3))
  · intro H ι V _ _ row d G hG hn hcon hr
    have hd := (pos_of_connected hG hn).resolve_right (not_not.2 hcon)
    refine le_C row d G fun w hw => ?_
    by_contra h
    rw [not_le, div_lt_iff₀ (geomMeans_pos row d hw)] at h
    obtain ⟨t, G', ht, h1, h2⟩ := exists_surplusCase hθ hε hG hd hn hcon hr hw h
    have h3 := (H _ _ _ _ G' (by positivity) hn h1).trans
      (C_le _ _ G' (w := fun x : V × Fin t => w x.1) fun x => hw _)
    rw [le_div_iff₀ (geomMeans_pos _ _ fun x => hw _)] at h3
    exact absurd h2 (not_lt.2 h3)

end Uncontract
