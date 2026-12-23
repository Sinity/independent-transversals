module

public import ClearRows.NearRing.Mean
public import ClearRows.NearRing.Order
import Mathlib.Tactic.Ring

/-!
# From labels to halves

Each row `i` has a probability distribution `P i` on the labels, and `a i u` is true for the labels
of one half. If the functions `F i` of two labels are bounded by functions `M i` of two halves,
pointwise or in the mean, then the sums `arc` for `F` are bounded by those for `M`.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Polynomial

variable {V : Type*} [Fintype V]

/-- The bounds for one place between two rows. The halves are `true` and `false`. For a label of the
half `false` in the first row and one of the half `true` in the second row the bound holds only in
the mean over one of them. -/
structure Dom (P P' : V → ℝ) (a a' : V → Bool) (F : V → V → ℝ[X]) (M : Bool → Bool → ℝ[X]) :
    Prop where
  nonneg : ∀ u v, Nonneg (F u v)
  nonneg' : ∀ i j, Nonneg (M i j)
  le : ∀ u v, P u ≠ 0 → P' v ≠ 0 → a u = true ∨ a' v = false → Le (F u v) (M (a u) (a' v))
  sum_right : ∀ u, P u ≠ 0 → a u = false →
    Le (∑ v, if a' v then C (P' v) * F u v else 0) (C (1 / 2) * M false true)
  sum_left : ∀ v, P' v ≠ 0 → a' v = true →
    Le (∑ u, if a u then 0 else C (P u) * F u v) (C (1 / 2) * M false true)

variable {n : ℕ} {P : ZMod n → V → ℝ} {a : ZMod n → V → Bool} {F : ZMod n → V → V → ℝ[X]}
  {M : ZMod n → Bool → Bool → ℝ[X]}

/-- Both halves of each row have the weight `1 / 2`. -/
structure Rows (P : ZMod n → V → ℝ) (a : ZMod n → V → Bool) : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_true : ∀ i, ∑ u, (if a i u then P i u else 0) = 1 / 2
  sum_false : ∀ i, ∑ u, (if a i u then 0 else P i u) = 1 / 2

lemma Rows.sum_one (h : Rows P a) (i : ZMod n) : ∑ u, P i u = 1 := by
  have e (u : V) : P i u = (if a i u then P i u else 0) + if a i u then 0 else P i u := by
    split_ifs <;> simp
  rw [sum_congr rfl fun u _ ↦ e u, sum_add_distrib, h.sum_true, h.sum_false]
  norm_num

/-- The mean is monotone. -/
lemma mean_le [NeZero n] (h : Rows P a) {f g : (ZMod n → V) → ℝ[X]} (hfg : ∀ x, Le (f x) (g x)) :
    Le (mean (fun i u ↦ C (P i u)) f) (mean (fun i u ↦ C (P i u)) g) := by
  rw [Le, mean, mean, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact Nonneg.sum fun x _ ↦ (Nonneg.prod fun i _ ↦ Nonneg.C (h.nonneg i _)).mul (hfg x).sub

lemma arc_nonneg {q : ZMod n → V → ℝ[X]} (hq : ∀ i u, Nonneg (q i u))
    (hF : ∀ i u v, Nonneg (F i u v)) (i : ZMod n) (m : ℕ) (u v : V) : Nonneg (arc q F i m u v) := by
  induction m generalizing v with
  | zero => exact hF i u v
  | succ m ih => exact Nonneg.sum fun l _ ↦ (ih l).mul ((hq _ _).mul (hF _ _ _))

/-- **The comparison.** -/
theorem arc_le (h : Rows P a) (hD : ∀ i, Dom (P i) (P (i + 1)) (a i) (a (i + 1)) (F i) (M i))
    (i : ZMod n) (m : ℕ) : ∀ u, P i u ≠ 0 →
      (∀ v, P (i + (m + 1 : ℕ)) v ≠ 0 → a i u = true ∨ a (i + (m + 1 : ℕ)) v = false ∨ 1 ≤ m →
        Le (arc (fun i u ↦ C (P i u)) F i m u v)
          (arc (fun _ _ ↦ C (1 / 2)) M i m (a i u) (a (i + (m + 1 : ℕ)) v))) ∧
      Le (∑ v, if a (i + (m + 1 : ℕ)) v then
          C (P (i + (m + 1 : ℕ)) v) * arc (fun i u ↦ C (P i u)) F i m u v else 0)
        (C (1 / 2) * arc (fun _ _ ↦ C (1 / 2)) M i m (a i u) true) := by
  have hq (i : ZMod n) (u : V) : Nonneg (C (P i u)) := Nonneg.C (h.nonneg i u)
  -- A pointwise bound gives a bound in the mean.
  have avg (j : ZMod n) {G : V → ℝ[X]} {B : ℝ[X]}
      (hG : ∀ v, P j v ≠ 0 → a j v = true → Le (G v) B) (hG0 : ∀ v, Nonneg (G v)) :
      Le (∑ v, if a j v then C (P j v) * G v else 0) (C (1 / 2) * B) := by
    rw [← h.sum_true j, map_sum, sum_mul]
    refine Le.sum fun v _ ↦ ?_
    by_cases hv : a j v = true
    · simp only [hv, ite_true]
      by_cases hP : P j v = 0
      · simpa [hP] using Le.refl 0
      · exact Le.mul (hq j v) (hG0 v) (Le.refl _) (hG v hP hv)
    · simpa [hv] using Le.refl 0
  have hF0 (m : ℕ) := arc_nonneg (F := F) hq (fun i ↦ (hD i).nonneg) i m
  have hM0 (m : ℕ) := arc_nonneg (F := M) (q := fun _ _ ↦ C (1 / 2))
    (fun _ _ ↦ Nonneg.C (by norm_num)) (fun i ↦ (hD i).nonneg') i m
  intro u hu
  induction m with
  | zero =>
    rw [zero_add, Nat.cast_one]
    refine ⟨fun v hv hh ↦ (hD i).le u v hu hv (by simpa using hh), ?_⟩
    rcases hau : a i u with _ | _
    · exact (hD i).sum_right u hu hau
    · exact avg _ (fun v hv hav ↦ by
        have := (hD i).le u v hu hv (.inl hau)
        rwa [hau, hav] at this) fun v ↦ (hD i).nonneg u v
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have er : i + ((m + 1 + 1 : ℕ) : ZMod n) = i + ((m + 1 : ℕ) : ZMod n) + 1 := by
      push_cast
      ring
    rw [er]
    have hr := hD (i + (m + 1 : ℕ))
    have key (v : V) (hv : P (i + (m + 1 : ℕ) + 1) v ≠ 0) :
        Le (arc (fun i u ↦ C (P i u)) F i (m + 1) u v)
          (arc (fun _ _ ↦ C (1 / 2)) M i (m + 1) (a i u) (a (i + (m + 1 : ℕ) + 1) v)) := by
      simp only [arc, Fintype.sum_bool]
      generalize hj : i + ((m + 1 : ℕ) : ZMod n) = j at *
      set G := arc (fun i u ↦ C (P i u)) F i m u
      set B := arc (fun _ _ ↦ C (1 / 2)) M i m (a i u)
      have split (l : V) : G l * (C (P j l) * F j l v) =
          (if a j l then C (P j l) * G l * F j l v else 0) +
            if a j l then 0 else G l * (C (P j l) * F j l v) := by
        split_ifs <;> ring
      rw [sum_congr rfl fun l _ ↦ split l, sum_add_distrib]
      refine Le.add ?_ ?_
      · refine Le.trans (q := (∑ l, if a j l then C (P j l) * G l else 0) *
          M j true (a (j + 1) v)) ?_ ?_
        · rw [sum_mul]
          refine Le.sum fun l _ ↦ ?_
          by_cases hl : a j l = true
          · simp only [hl, ite_true]
            by_cases hP : P j l = 0
            · simpa [hP] using Le.refl 0
            · have := hr.le l v hP hv (.inl hl)
              rw [hl] at this
              exact Le.mul ((hq j l).mul (hF0 m u l)) (hr.nonneg l v) (Le.refl _) this
          · simpa [hl] using Le.refl 0
        · rw [← mul_assoc, mul_comm (B true)]
          refine Le.mul (Nonneg.sum fun l _ ↦ ?_) (hr.nonneg' _ _) ih2 (Le.refl _)
          split_ifs
          exacts [(hq j l).mul (hF0 m u l), Nonneg.zero]
      · refine Le.trans (q := B false * ∑ l, if a j l then 0 else C (P j l) * F j l v) ?_ ?_
        · rw [mul_sum]
          refine Le.sum fun l _ ↦ ?_
          by_cases hl : a j l = true
          · simpa [hl] using Le.refl 0
          · rw [Bool.not_eq_true] at hl
            simp only [hl, Bool.false_eq_true, ite_false]
            by_cases hP : P j l = 0
            · simpa [hP] using Le.refl 0
            · have := ih1 l hP (.inr (.inl hl))
              rw [hl] at this
              exact Le.mul (hF0 m u l) ((hq j l).mul (hr.nonneg l v)) this (Le.refl _)
        · refine Le.mul (hM0 m _ _) (Nonneg.sum fun l _ ↦ ?_) (Le.refl _) ?_
          · split_ifs
            exacts [Nonneg.zero, (hq j l).mul (hr.nonneg l v)]
          rcases hav : a (j + 1) v with _ | _
          · rw [← h.sum_false j, map_sum, sum_mul]
            refine Le.sum fun l _ ↦ ?_
            by_cases hl : a j l = true
            · simpa [hl] using Le.refl 0
            · rw [Bool.not_eq_true] at hl
              simp only [hl, Bool.false_eq_true, ite_false]
              by_cases hP : P j l = 0
              · simpa [hP] using Le.refl 0
              · have := hr.le l v hP hv (.inr hav)
                rw [hl, hav] at this
                exact Le.mul (hq j l) (hr.nonneg l v) (Le.refl _) this
          · exact hr.sum_left v hv hav
    refine ⟨fun v hv _ ↦ key v hv, avg _ (fun v hv hav ↦ ?_) (hF0 _ u)⟩
    have := key v hv
    rwa [hav] at this

end ClearRows.NearRing
