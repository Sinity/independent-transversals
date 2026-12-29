module

public import Uncontract.Basic

/-! # Copies of labels

Every label gets `t` copies, and in every bundle `K_{t,t}` of copies of a conflict an `s`-regular part
`D` is removed. The weight of all transversals grows by a factor `t ^ n` and by `O(s / t)`. -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

/-- A symmetric relation on `t` elements in which every element has `s` partners. -/
theorem exists_regular (s t : ℕ) (ht : 0 < t) (hs : s ≤ t) : ∃ D : Fin t → Fin t → Prop,
    (∀ i l, D i l → D l i) ∧ ∀ i, #{l | D i l} = s := by
  have : NeZero t := ⟨ht.ne'⟩
  refine ⟨fun i l => (i + l).val < s, fun i l h => by simp only at h ⊢; rwa [add_comm], fun i => ?_⟩
  simp only
  have h : #{l : Fin t | (i + l).val < s} = #{l : Fin t | l.val < s} :=
    card_equiv (Equiv.addLeft i) (by simp)
  rw [h]
  have e : ({l : Fin t | l.val < s} : Finset (Fin t)) =
      (univ : Finset (Fin s)).map (Fin.castLEEmb hs) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨l, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  rw [e, card_map, card_univ, Fintype.card_fin]

variable {ι V : Type} [Fintype ι] [Fintype V]

theorem card_not {t s : ℕ} {D : Fin t → Fin t → Prop} (hD : ∀ i, #{l | D i l} = s) (i : Fin t) :
    #{l | ¬ D i l} = t - s := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin t))) (fun l => D i l)
  rw [hD, card_univ, Fintype.card_fin] at this
  omega

theorem card_pairs {t s : ℕ} {D : Fin t → Fin t → Prop} (hD : ∀ i, #{l | D i l} = s) :
    #{p : Fin t × Fin t | D p.1 p.2} = t * s := by
  rw [card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter, hD]
  simp

/-- A given pair of rows gets a pair of `D` in a share `s / t` of all choices of copies. -/
theorem card_choices {t s : ℕ} {D : Fin t → Fin t → Prop} (hD : ∀ i, #{l | D i l} = s) {i j : ι}
    (hij : i ≠ j) : #{I : ι → Fin t | D (I i) (I j)} * t = s * t ^ Fintype.card ι := by
  have h1 : #{I : ι → Fin t | D (I i) (I j)} * t =
      #{p : (ι → Fin t) × Fin t | D (p.1 i) (p.1 j)} := by
    rw [card_filter, card_filter, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    split_ifs <;> simp
  have h2 : #{p : (ι → Fin t) × Fin t | D (p.1 i) (p.1 j)} =
      #{p : (ι → Fin t) × Fin t | D (p.1 i) p.2} := by
    refine card_nbij' (fun p => (Function.update p.1 j p.2, p.1 j))
      (fun p => (Function.update p.1 j p.2, p.1 j)) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [Function.update_of_ne hij] using hp
    · intro p hp
      simpa [Function.update_of_ne hij] using hp
    · intro p _; simp
    · intro p _; simp
  rw [h1, h2, card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter, hD]
  simp [mul_comm]

/-- The weight of all choices of one label in every row. -/
noncomputable def allChoices (row : V → ι) (w : V → ℝ) : ℝ :=
  ∑ T : ι → V with ∀ i, row (T i) = i, ∏ i, w (T i)

theorem allChoices_nonneg (row : V → ι) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) : 0 ≤ allChoices row w :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

/-- Copies without an `s`-regular part of every bundle. New conflicts only lower the left side. -/
theorem total_copies_le (row : V → ι) (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {t s : ℕ} (ht : 0 < t) {D : Fin t → Fin t → Prop} (hD : ∀ i, #{l | D i l} = s)
    (H : SimpleGraph (V × Fin t))
    (hH : ∀ x y i l, G.Adj x y → ¬ D i l → H.Adj (x, i) (y, l)) :
    total (fun x : V × Fin t => row x.1) H (fun x => w x.1) ≤
      (t : ℝ) ^ Fintype.card ι * (total row G w + s / t * allChoices row w) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let good : (ι → V) → (ι → Fin t) → Prop := fun T I =>
    (∀ i, row (T i) = i) ∧ ∀ i j, ¬ H.Adj (T i, I i) (T j, I j)
  have h1 : total (fun x : V × Fin t => row x.1) H (fun x => w x.1) =
      ∑ T : ι → V, ∑ I : ι → Fin t, if good T I then ∏ i, w (T i) else 0 := by
    rw [total, transversals, sum_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => V) (fun _ => Fin t)) _ _
      fun T => ?_
    rfl
  have h2 : ∀ T : ι → V, (∑ I : ι → Fin t, if good T I then ∏ i, w (T i) else 0) ≤
      (t : ℝ) ^ Fintype.card ι * ((if T ∈ transversals row G then ∏ i, w (T i) else 0) +
        s / t * if ∀ i, row (T i) = i then ∏ i, w (T i) else 0) := by
    intro T
    have hp : 0 ≤ ∏ i, w (T i) := prod_nonneg fun _ _ => hw _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hr : ∀ i, row (T i) = i
    · rw [ite_eq_left hr]
      by_cases hT : T ∈ transversals row G
      · rw [ite_eq_left hT]
        have : (#{I | good T I} : ℝ) ≤ (t : ℝ) ^ Fintype.card ι := by
          have := card_le_univ ({I | good T I} : Finset (ι → Fin t))
          rw [Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
        have h3 : 0 ≤ (t : ℝ) ^ Fintype.card ι * (s / t * ∏ i, w (T i)) := by positivity
        nlinarith
      · rw [ite_eq_right hT, zero_add]
        obtain ⟨i, j, hij⟩ : ∃ i j, G.Adj (T i) (T j) := by
          by_contra h; push Not at h
          exact hT (mem_transversals.2 ⟨hr, h⟩)
        have hne : i ≠ j := by rintro rfl; exact G.irrefl hij
        have h3 := card_choices hD hne
        have h4 : #{I | good T I} ≤ #{I : ι → Fin t | D (I i) (I j)} := by
          refine card_le_card fun I hI => ?_
          simp only [mem_filter, mem_univ, true_and] at hI ⊢
          by_contra h
          exact hI.2 i j (hH _ _ _ _ hij h)
        have h5 : (#{I | good T I} : ℝ) ≤ (t : ℝ) ^ Fintype.card ι * (s / t) := by
          rw [mul_div_assoc', le_div_iff₀ ht']
          calc (#{I | good T I} : ℝ) * t ≤ #{I : ι → Fin t | D (I i) (I j)} * t := by gcongr
            _ = _ := by rw [mul_comm ((t : ℝ) ^ _)]; exact_mod_cast h3
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 hp
    · have : ({I | good T I} : Finset (ι → Fin t)) = ∅ :=
        filter_false_of_mem fun I _ h => hr h.1
      have hT : T ∉ transversals row G := fun h => hr (mem_transversals.1 h).1
      rw [this, ite_eq_right hr, ite_eq_right hT]; simp
  rw [h1]
  refine (sum_le_sum fun T _ => h2 T).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter, filter_mem_eq_inter,
    univ_inter]
  rfl

end Uncontract
