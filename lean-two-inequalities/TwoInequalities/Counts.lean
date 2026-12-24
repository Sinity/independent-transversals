module

public import TwoInequalities.Second
public import TwoInequalities.OnePartner
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# From the two inequalities to the count

Add a row without conflicts to a system. The second inequality for the larger system bounds the count
of the smaller one. With labels of mass `1 / d` this gives the number of independent transversals.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

section Quotients

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R}

/-- The two inequalities together. -/
theorem two_le_count_of_both (first : 2 ≤ ∑ r, count G m 0 univ / count G m 0 (univ.erase r))
    (second : Second G m) : 2 ≤ count G m 0 univ := by
  have h0 : 0 ≤ ∑ r, 1 / count G m 0 (univ.erase r) :=
    sum_nonneg fun r _ ↦ (one_div_pos.mpr (second.1 r)).le
  simp only [div_eq_mul_one_div (count G m 0 univ), ← mul_sum] at first
  by_contra! hlt
  rcases le_total (count G m 0 univ) 0 with h | h
  · linarith [mul_nonpos_of_nonpos_of_nonneg h h0]
  · linarith [mul_le_of_le_one_right h second.2]

/-- A row without conflicts doubles the count. -/
theorem count_of_free_row (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) {r₀ : R}
    (free : ∀ a, ∀ v : Σ r, L r, v.1 ≠ r₀ → ¬ G.Adj ⟨r₀, a⟩ v) (h : r₀ ∈ A) :
    count G m 0 A = 2 * count G m 0 (A.erase r₀) := by
  rw [count_eq_sub rows h, sum_eq_zero fun a _ ↦ ?_, sub_zero, Pi.zero_apply, zero_add]
  rw [blocked_eq_zero fun u hu hadj ↦ absurd hadj (free a u hu), mul_zero]

/-- The second inequality for a system in which the row `r₀` has no conflicts bounds the count of the
other rows. -/
theorem le_count_of_free_row (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) {r₀ : R}
    (free : ∀ a, ∀ v : Σ r, L r, v.1 ≠ r₀ → ¬ G.Adj ⟨r₀, a⟩ v) (old : ∃ r, r ≠ r₀)
    (second : Second G m) : 1 < count G m 0 (univ.erase r₀) ∧
      2 / (2 - ∑ r ∈ univ.erase r₀, 1 / count G m 0 ((univ.erase r₀).erase r)) ≤
        count G m 0 (univ.erase r₀) := by
  obtain ⟨pos, le⟩ := second
  have h1 : ∀ r ∈ univ.erase r₀,
      count G m 0 (univ.erase r) = 2 * count G m 0 ((univ.erase r₀).erase r) := by
    intro r hr
    rw [count_of_free_row rows free (mem_erase.mpr ⟨(ne_of_mem_erase hr).symm, mem_univ _⟩),
      erase_right_comm]
  have hpos : ∀ r ∈ univ.erase r₀, 0 < count G m 0 ((univ.erase r₀).erase r) := by
    intro r hr
    linarith [pos r, h1 r hr]
  have hsum : 0 < ∑ r ∈ univ.erase r₀, 1 / count G m 0 ((univ.erase r₀).erase r) :=
    sum_pos (fun r hr ↦ one_div_pos.mpr (hpos r hr))
      (old.imp fun r hr ↦ mem_erase.mpr ⟨hr, mem_univ r⟩)
  rw [← add_sum_erase _ _ (mem_univ r₀), sum_congr rfl fun r hr ↦ by
    rw [h1 r hr, ← one_div_mul_one_div, mul_comm], ← sum_mul] at le
  set h := ∑ r ∈ univ.erase r₀, 1 / count G m 0 ((univ.erase r₀).erase r)
  have hZ := pos r₀
  set Z := count G m 0 (univ.erase r₀)
  have h2 : 1 ≤ Z * (1 - h / 2) := by
    rw [← div_le_iff₀' hZ]
    linarith
  have h3 : 0 < 2 - h := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [div_le_iff₀ h3]
  linarith

end Quotients

/-! ### Adding a row -/

section AddRow

variable {n : ℕ}

theorem decidableEq_fin (n : ℕ) :
    (fun a b : Fin n ↦ Classical.propDecidable (a = b)) = instDecidableEqFin n :=
  Subsingleton.elim _ _

/-- The labels of the rows `1, …, n` among those of the rows `0, …, n`. -/
def succLabel (L : Fin (n + 1) → Type*) : (Σ r : Fin n, L r.succ) ↪ Σ r, L r where
  toFun v := ⟨v.1.succ, v.2⟩
  inj' := by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    obtain rfl := Fin.succ_injective _ (congrArg Sigma.fst h)
    simpa using h

/-- The count of the rows `1, …, n`. -/
theorem count_map_succ {L : Fin (n + 1) → Type*} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset (Fin n)) :
    count G m 0 (A.map (Fin.succEmb n)) =
      count (G.comap (succLabel L)) (m ∘ succLabel L) 0 A := by
  have h0 : (0 : Fin (n + 1)) ∉ A.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
  simp only [count, total, mul_one]
  rw [decidableEq_fin, decidableEq_fin, ← (Fin.consEquiv fun r ↦ Option (L r)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_option,
    sum_eq_zero (s := univ) (f := fun a : L 0 ↦ _) fun a _ ↦ sum_eq_zero fun x _ ↦ ?_, add_zero]
  · refine sum_congr rfl fun x _ ↦ ?_
    have h1 : Compatible G (Fin.cons none x : ∀ r, Option (L r)) ↔
        Compatible (G.comap (succLabel L)) x := by
      constructor
      · intro h r s hrs a ha b hb
        exact h r.succ s.succ (fun e ↦ hrs (Fin.succ_injective _ e)) a ha b hb
      · intro h r s
        refine Fin.cases ?_ (fun r ↦ ?_) r
        · intro _ a ha
          simp at ha
        refine Fin.cases ?_ (fun s ↦ ?_) s
        · intro _ a _ b hb
          simp at hb
        intro hrs a ha b hb
        exact h r s (fun e ↦ hrs (congrArg Fin.succ e)) a ha b hb
    have h2 : ∏ r, factor m 0 (A.map (Fin.succEmb n)) r
        ((Fin.cons none x : ∀ r, Option (L r)) r) =
          ∏ r, factor (m ∘ succLabel L) 0 A r (x r) := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, factor, ite_eq_right h0, one_mul]
      refine prod_congr rfl fun r _ ↦ ?_
      rw [Fin.cons_succ]
      cases x r <;> simp [factor, succLabel]
    simp only [Fin.consEquiv_apply, h1, h2]
  · rw [prod_factor_eq_zero h0 (by simp), ite_self]

variable {L : Fin n → Type} [∀ r, Fintype (L r)]

/-- The labels with one more row, which has a single label. -/
abbrev AddRow (L : Fin n → Type) : Fin (n + 1) → Type := Fin.cons Unit L

instance : ∀ r, Fintype (AddRow L r) :=
  Fin.cases (inferInstanceAs (Fintype Unit)) fun r ↦ inferInstanceAs (Fintype (L r))

/-- The masses with one more row, whose label has mass `2`. -/
def addMass (m : (Σ r, L r) → ℝ) (v : Σ r, AddRow L r) : ℝ :=
  Fin.cases (motive := fun r ↦ AddRow L r → ℝ) (fun _ ↦ 2) (fun r a ↦ m ⟨r, a⟩) v.1 v.2

/-- The old conflicts. -/
def addGraph (G : SimpleGraph (Σ r, L r)) : SimpleGraph (Σ r, AddRow L r) :=
  G.map (succLabel (AddRow L))

variable (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

omit [∀ r, Fintype (L r)] in
theorem addGraph_free (a : AddRow L 0) (v : Σ r, AddRow L r) : ¬ (addGraph G).Adj ⟨0, a⟩ v := by
  intro h
  obtain ⟨u, w, -, h, -⟩ := (SimpleGraph.map_adj (succLabel (AddRow L)) G _ _).mp h
  exact Fin.succ_ne_zero _ (congrArg Sigma.fst h)

omit [∀ r, Fintype (L r)] in
theorem addMass_nonneg (hm : ∀ v, 0 ≤ m v) (v : Σ r, AddRow L r) : 0 ≤ addMass m v := by
  obtain ⟨r, a⟩ := v
  induction r using Fin.cases with
  | zero => exact zero_le_two
  | succ r => exact hm ⟨r, a⟩

theorem sum_addMass (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (r : Fin (n + 1)) :
    ∑ a, addMass m ⟨r, a⟩ = 2 := by
  induction r using Fin.cases with
  | zero => exact Fintype.sum_unique (ι := Unit) fun _ ↦ (2 : ℝ)
  | succ r => exact rows r

theorem load_addGraph (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (v : Σ r, AddRow L r) :
    ∑ u, conflict (addGraph G) v u * addMass m u ≤ 1 := by
  obtain ⟨r, a⟩ := v
  induction r using Fin.cases with
  | zero =>
    refine (sum_eq_zero fun u _ ↦ ?_).trans_le zero_le_one
    rw [conflict, ite_eq_right fun h ↦ addGraph_free G a u h.2, zero_mul]
  | succ r =>
    rw [Fintype.sum_sigma, Fin.sum_univ_succ, sum_eq_zero fun b _ ↦ by
      rw [conflict, ite_eq_right fun h ↦ addGraph_free G b _ h.2.symm, zero_mul], zero_add]
    refine le_trans (le_of_eq ?_) (load ⟨r, a⟩)
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun b _ ↦ ?_
    have h1 : (addGraph G).Adj ⟨r.succ, a⟩ ⟨s.succ, b⟩ ↔ G.Adj ⟨r, a⟩ ⟨s, b⟩ :=
      SimpleGraph.map_adj_apply (f := succLabel (AddRow L)) (a := ⟨r, a⟩) (b := ⟨s, b⟩)
    have h2 : conflict (addGraph G) ⟨r.succ, a⟩ ⟨s.succ, b⟩ = conflict G ⟨r, a⟩ ⟨s, b⟩ := by
      unfold conflict
      split_ifs with h3 h4 h4
      · rfl
      · exact absurd ⟨fun e ↦ h3.1 (congrArg Fin.succ e), h1.mp h3.2⟩ h4
      · exact absurd ⟨fun e ↦ h4.1 (Fin.succ_injective _ e), h1.mpr h4.2⟩ h3
      · rfl
    rw [h2]
    rfl

theorem count_addGraph (A : Finset (Fin n)) :
    count (addGraph G) (addMass m) 0 (A.map (Fin.succEmb n)) = count G m 0 A :=
  (count_map_succ _ _ A).trans
    (congrArg (fun H ↦ count H m 0 A) (SimpleGraph.comap_map_eq (succLabel (AddRow L)) G))

/-- If the system with one more row satisfies the second inequality, the count is more than `1`. -/
theorem le_count_of_addRow (hn : 1 ≤ n) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (second : Second (addGraph G) (addMass m)) : 1 < count G m 0 univ ∧
      2 / (2 - ∑ r, 1 / count G m 0 (univ.erase r)) ≤ count G m 0 univ := by
  have h := le_count_of_free_row (sum_addMass m rows) (r₀ := 0)
    (fun a v _ ↦ addGraph_free G a v) ⟨Fin.succ ⟨0, hn⟩, Fin.succ_ne_zero _⟩ second
  have h1 : (univ : Finset (Fin (n + 1))).erase 0 = univ.map (Fin.succEmb n) := by
    ext r
    induction r using Fin.cases <;> simp [Fin.succ_ne_zero]
  have h2 : ∀ r : Fin n, (univ.map (Fin.succEmb n)).erase (Fin.succEmb n r) =
      (univ.erase r).map (Fin.succEmb n) := fun r ↦ (map_erase _ _ _).symm
  rw [decidableEq_fin, h1, sum_map] at h
  simpa only [h2, count_addGraph] using h

end AddRow

/-! ### Independent transversals -/

section Transversals

variable {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))

/-- The graph on the labels of `n` rows of `2 * d` labels. -/
def rowsOf : SimpleGraph (Σ _ : Fin n, Fin (2 * d)) := G.comap fun v ↦ (v.1, v.2)

theorem sum_mass (hd : 1 ≤ d) : ∑ _a : Fin (2 * d), (1 / d : ℝ) = 2 := by
  have : (d : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem load_rowsOf (hd : 1 ≤ d) (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (v : Σ _ : Fin n, Fin (2 * d)) :
    ∑ u, conflict (rowsOf G) v u * (1 / d : ℝ) ≤ 1 := by
  have h1 : ∑ u, conflict (rowsOf G) v u ≤ #{w | G.Adj (v.1, v.2) w} := by
    rw [card_filter, Nat.cast_sum, ← (Equiv.sigmaEquivProd (Fin n) (Fin (2 * d))).sum_comp]
    refine sum_le_sum fun u _ ↦ ?_
    simp only [conflict, rowsOf, SimpleGraph.comap_adj, Equiv.sigmaEquivProd_apply]
    split_ifs <;> simp_all
  have h2 : (0 : ℝ) < d := by positivity
  rw [← sum_mul, mul_one_div, div_le_one h2]
  exact h1.trans (by exact_mod_cast hdeg _)

/-- The number of independent transversals is `d ^ n` times the count. -/
theorem card_eq_mul_count (hd : 1 ≤ d) :
    (#{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} : ℝ) =
      d ^ n * count (rowsOf G) (fun _ ↦ 1 / d) 0 univ := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [card_filter, Nat.cast_sum, count, total, mul_sum]
  refine sum_of_injOn (fun (f : Fin n → Fin (2 * d)) r ↦ some (f r)) ?_ (by simp) ?_ ?_
  · intro f _ g _ h
    exact funext fun r ↦ Option.some_injective _ (congrFun h r)
  · intro x _ hx
    have : ∃ r, x r = none := by
      by_contra! h
      choose f hf using fun r ↦ Option.ne_none_iff_exists'.mp (h r)
      exact hx ⟨f, by simp, funext fun r ↦ (hf r).symm⟩
    obtain ⟨r, hr⟩ := this
    rw [prod_eq_zero (mem_univ r) (by simp [hr, factor])]
    simp
  · intro f _
    have h1 : Compatible (rowsOf G) (fun r ↦ some (f r)) ↔
        ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j) := by
      simp [Compatible, rowsOf]
    simp only [h1, factor, mem_univ, ite_true, prod_const, card_univ, Fintype.card_fin, mul_one]
    split_ifs
    · rw [Nat.cast_one, ← mul_pow, mul_one_div_cancel hd0, one_pow]
    · simp

end Transversals

end TwoInequalities
