import Definitions
import Ring.TotalEquality

/-!
# Two descriptions of a system

The published theorems use a graph on the labels `Σ r, L r` and choices `x : ∀ r, Option (L r)`.
`ExactRows.System` uses sets of labels. Both give the same sums.
-/

open Finset
open scoped Classical

namespace Total

open ExactRows ExactRows.System

variable {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {V : Type} [Fintype V] {n : ℕ}

/-- The systems `G, m` and `S` agree under a renaming of the rows and labels. Edges inside a row of
`G` play no role. -/
structure Same (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (S : System V n) (e : R ≃ Fin n)
    (φ : (Σ r, L r) ≃ V) : Prop where
  row (v) : S.row (φ v) = e v.1
  w (v) : S.w (φ v) = m v
  edge (u v) : S.edge (φ u) (φ v) ↔ u.1 ≠ v.1 ∧ G.Adj u v

variable {S : System V n} {e : R ≃ Fin n} {φ : (Σ r, L r) ≃ V}

/-- The set of labels of a choice. -/
noncomputable def labels (φ : (Σ r, L r) ≃ V) (x : ∀ r, Option (L r)) : Finset V :=
  univ.filter fun v ↦ x (φ.symm v).1 = some (φ.symm v).2

lemma mem_labels {x : ∀ r, Option (L r)} (v : Σ r, L r) : φ v ∈ labels φ x ↔ x v.1 = some v.2 := by
  rw [labels, mem_filter, and_iff_right (mem_univ _), φ.symm_apply_apply v]

lemma ok_iff (h : Same G m S e φ) (u v : Σ r, L r) :
    S.ok (φ u) (φ v) ↔ u.1 ≠ v.1 ∧ ¬ G.Adj u v := by
  rw [System.ok, h.row, h.row, h.edge, Ne, e.injective.eq_iff]
  tauto

lemma choice_iff (h : Same G m S e φ) (x : ∀ r, Option (L r)) :
    IsChoice G univ x ↔ (labels φ x : Set V).Pairwise S.ok := by
  constructor
  · intro hx p hp q hq hpq
    obtain ⟨u, rfl⟩ := φ.surjective p
    obtain ⟨v, rfl⟩ := φ.surjective q
    rw [mem_coe, mem_labels] at hp hq
    have hr : u.1 ≠ v.1 := by
      obtain ⟨r, a⟩ := u
      obtain ⟨s, b⟩ := v
      rintro rfl
      have : a = b := Option.some.inj (hp.symm.trans hq)
      exact hpq (by rw [this])
    exact (ok_iff h u v).mpr ⟨hr, hx.2 _ _ hr _ _ hp hq⟩
  · intro hs
    refine ⟨fun r hr ↦ absurd (mem_univ r) hr, fun r s hrs a b ha hb ↦ ?_⟩
    have h1 : φ ⟨r, a⟩ ∈ labels φ x := (mem_labels _).mpr ha
    have h2 : φ ⟨s, b⟩ ∈ labels φ x := (mem_labels _).mpr hb
    refine ((ok_iff h _ _).mp (hs h1 h2 fun e ↦ hrs ?_)).2
    exact congrArg Sigma.fst (φ.injective e)

/-- A sum over choices is a sum over legal sets. -/
lemma sum_choices (h : Same G m S e φ) (f : Finset V → ℝ) :
    ∑ x with IsChoice G univ x, f (labels φ x) =
      ∑ s ∈ univ.filter fun s : Finset V ↦ (s : Set V).Pairwise S.ok, f s := by
  refine sum_bij (fun x _ ↦ labels φ x) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (choice_iff h x).mp (mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    funext r
    refine Option.ext fun a ↦ ?_
    rw [← mem_labels (φ := φ) ⟨r, a⟩, hxy, mem_labels]
  · intro s hs
    have hs := (mem_filter.mp hs).2
    let x : ∀ r, Option (L r) := fun r ↦
      if h : ∃ a, φ ⟨r, a⟩ ∈ s then some h.choose else none
    have hx : labels φ x = s := by
      ext p
      obtain ⟨⟨r, a⟩, rfl⟩ := φ.surjective p
      rw [mem_labels]
      constructor
      · intro ha
        simp only [x] at ha
        split_ifs at ha with h1
        rw [← Option.some.inj ha]
        exact h1.choose_spec
      · intro ha
        have h1 : ∃ a, φ ⟨r, a⟩ ∈ s := ⟨a, ha⟩
        simp only [x, dite_eq_left h1]
        by_contra h2
        exact ((ok_iff h _ _).mp (hs h1.choose_spec ha fun e ↦ h2 (by
          have := φ.injective e
          simpa using this))).1 rfl
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (choice_iff h x).mpr (hx.symm ▸ hs)⟩, hx⟩

lemma weight_eq (h : Same G m S e φ) (t : ℝ) (x : ∀ r, Option (L r)) :
    weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x = ∏ p ∈ labels φ x, t * S.w p := by
  have h1 : ∏ p ∈ labels φ x, t * S.w p =
      ∏ v : Σ r, L r, if x v.1 = some v.2 then t * m v else 1 := by
    rw [labels, prod_filter, ← Equiv.prod_comp φ]
    exact prod_congr rfl fun v _ ↦ by rw [φ.symm_apply_apply v, h.w]
  rw [h1, Fintype.prod_sigma, weight]
  refine prod_congr rfl fun r _ ↦ ?_
  cases hx : x r with
  | none => simp [hx]
  | some a => simp [hx]

lemma none_iff (h : Same G m S e φ) (x : ∀ r, Option (L r)) (i : R) :
    x i = none ↔ ∀ p ∈ labels φ x, S.row p ≠ e i := by
  constructor
  · intro hx p hp hr
    obtain ⟨⟨r, a⟩, rfl⟩ := φ.surjective p
    rw [h.row] at hr
    obtain rfl := e.injective hr
    rw [mem_labels, hx] at hp
    cases hp
  · intro hp
    by_contra hx
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hx
    exact hp (φ ⟨i, a⟩) ((mem_labels _).mpr ha) (h.row _)

theorem total_eq (h : Same G m S e φ) (t : ℝ) :
    ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x = Ring.Q S t := by
  rw [sum_congr rfl fun x _ ↦ weight_eq h t x,
    sum_choices h fun s ↦ ∏ p ∈ s, t * S.w p, Ring.Q]
  exact sum_congr (by ext s; simp only [mem_filter]) fun _ _ ↦ rfl

theorem used_eq (h : Same G m S e φ) (t : ℝ) (i : R) :
    ∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x =
      Ring.Q S t - Ring.vacant S (e i) t := by
  have h1 : ∑ x with IsChoice G univ x ∧ x i = none,
      weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x = Ring.vacant S (e i) t := by
    have h2 := sum_choices h fun s ↦ if ∀ p ∈ s, S.row p ≠ e i then ∏ p ∈ s, t * S.w p else 0
    conv_rhs at h2 => rw [← sum_filter, filter_filter]
    refine Eq.trans ?_ (h2.trans (sum_congr (by ext s; simp only [mem_filter]) fun _ _ ↦ rfl))
    rw [← filter_filter, sum_filter]
    exact sum_congr rfl fun x _ ↦ if_congr (none_iff h x i) (weight_eq h t x) rfl
  rw [← h1, ← total_eq h, ← filter_filter, ← filter_filter, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

end Total
