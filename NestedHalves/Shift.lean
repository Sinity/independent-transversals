module

public import NestedHalves.RemoveRow
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# From conflict probabilities to graphs

`RowBound k` is the bound `2 / 2 ^ k` for `k` rows of labels with weights and a graph on them.
`fractional_bound` extends it to rational conflict probabilities `t u v`. Let `N` be a common
denominator. Every label `a` is replaced by `N` labels `(a, z)`, with `z` in `ZMod N`. The labels
`(a, y)` and `(b, z)` of the rows `i < j` are joined if `z - y + s (i, j)` is one of the first
`N * t` residues. For every `s` the degrees are those of `t`. If the shifts `s (i, j)` are random
and independent, then so are the conflicts between the chosen labels, with the probabilities `t`.
So the bound holds on average over `s`.
-/

noncomputable section
open Finset
namespace NestedHalves

open scoped Classical in
/-- The bound for `k` rows of labels with weights, whose conflicts are the edges of a graph. -/
def RowBound (k : ℕ) : Prop :=
  ∀ (L : Fin k → Type) [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ), (∀ v, 0 ≤ w v) →
    (∀ i, ∑ x, w ⟨i, x⟩ = 1) → ∀ G : SimpleGraph (Σ i, L i),
      (∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) →
        2 / 2 ^ k ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩

/-- A common denominator. -/
theorem exists_denominator {α : Type*} [Fintype α] {f : α → ℝ} (hf : Rational f)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : α → ℕ, ∀ a, m a ≤ N ∧ (m a : ℝ) = N * f a := by
  choose q hq using hf
  have hq : ∀ a, (q a : ℝ) = f a := hq
  have q0 : ∀ a, 0 ≤ q a := fun a => by exact_mod_cast (hq a).symm ▸ h0 a
  refine ⟨∏ a, (q a).den, prod_pos fun a _ => (q a).pos, ?_⟩
  have key : ∀ a, ∃ m : ℕ, (m : ℚ) = (∏ b, (q b).den : ℕ) * q a := by
    intro a
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun b => (q b).den) (mem_univ a)
    refine ⟨c * (q a).num.toNat, ?_⟩
    have h2 : (((q a).num.toNat : ℤ) : ℚ) = (q a).num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (q0 a))]
    have h3 : (q a).den * q a = (q a).num := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (q a)
    rw [hc]
    push_cast at h2 ⊢
    rw [h2, ← h3]
    ring
  choose m hm using key
  have hm' : ∀ a, (m a : ℝ) = (∏ b, (q b).den : ℕ) * f a := fun a => by
    have h := congrArg (Rat.cast : ℚ → ℝ) (hm a)
    rwa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, hq] at h
  refine ⟨m, fun a => ⟨?_, hm' a⟩⟩
  have : (m a : ℝ) ≤ (∏ b, (q b).den : ℕ) := by
    rw [hm']
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h1 a)
  exact_mod_cast this

/-! ## Residues -/

section
variable {N : ℕ} [NeZero N]

theorem sum_val_lt {m : ℕ} (hm : m ≤ N) :
    ∑ z : ZMod N, (if z.val < m then (1 : ℝ) else 0) = m := by
  have h : (univ.filter fun z : ZMod N => z.val < m).card = m := by
    conv_rhs => rw [← card_range m]
    refine card_nbij' ZMod.val (fun n => (n : ZMod N)) (fun z hz => ?_) (fun n hn => ?_)
      (fun z _ => ZMod.natCast_zmod_val z) fun n hn => ?_
    · simpa using hz
    · have hn := mem_range.mp hn
      simpa [ZMod.val_natCast_of_lt (hn.trans_le hm)] using hn
    · exact ZMod.val_natCast_of_lt ((mem_range.mp hn).trans_le hm)
  rw [sum_boole, h]

theorem sum_right {m : ℕ} (hm : m ≤ N) (y s : ZMod N) :
    ∑ z : ZMod N, (if (z - y + s).val < m then (1 : ℝ) else 0) = m := by
  refine Eq.trans (sum_congr rfl fun z _ => ?_) ((Equiv.sum_comp (Equiv.addRight (s - y))
    fun z : ZMod N => if z.val < m then (1 : ℝ) else 0).trans (sum_val_lt hm))
  change _ = if (z + (s - y)).val < m then (1 : ℝ) else 0
  rw [sub_add_eq_add_sub, add_sub_assoc]

theorem sum_left {m : ℕ} (hm : m ≤ N) (z s : ZMod N) :
    ∑ y : ZMod N, (if (z - y + s).val < m then (1 : ℝ) else 0) = m := by
  refine Eq.trans (sum_congr rfl fun y _ => ?_) ((Equiv.sum_comp (Equiv.subLeft (z + s))
    fun y : ZMod N => if y.val < m then (1 : ℝ) else 0).trans (sum_val_lt hm))
  change _ = if (z + s - y).val < m then (1 : ℝ) else 0
  rw [sub_add_eq_add_sub]

theorem sum_shift {m : ℕ} (hm : m ≤ N) (y z : ZMod N) :
    ∑ s : ZMod N, (if (z - y + s).val < m then (0 : ℝ) else 1) = N - m := by
  have h : ∑ s : ZMod N, (if (z - y + s).val < m then (1 : ℝ) else 0) = m :=
    (Equiv.sum_comp (Equiv.addLeft (z - y))
      fun s : ZMod N => if s.val < m then (1 : ℝ) else 0).trans (sum_val_lt hm)
  have e : ∀ s : ZMod N, (if (z - y + s).val < m then (0 : ℝ) else 1) =
      1 - if (z - y + s).val < m then (1 : ℝ) else 0 := fun s => by split_ifs <;> norm_num
  rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, h, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]

end

/-! ## The shifted graphs -/

variable {k : ℕ} {L : Fin k → Type} [∀ i, Fintype (L i)] {N : ℕ}

/-- The graph with the shifts `s`. -/
def shifted (m : (Σ i, L i) → (Σ i, L i) → ℕ) (s : Fin k × Fin k → ZMod N) :
    SimpleGraph (Σ i, L i × ZMod N) :=
  SimpleGraph.fromRel fun u v => u.1 < v.1 ∧
    (v.2.2 - u.2.2 + s (u.1, v.1)).val < m ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩

omit [∀ i, Fintype (L i)] in
theorem shifted_adj {m : (Σ i, L i) → (Σ i, L i) → ℕ} {s : Fin k × Fin k → ZMod N}
    {u v : Σ i, L i × ZMod N} (h : u.1 < v.1) : (shifted m s).Adj u v ↔
      (v.2.2 - u.2.2 + s (u.1, v.1)).val < m ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩ := by
  rw [shifted, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h1 | h1⟩
    exacts [h1.2, absurd h1.1 h.not_gt]
  · exact fun h1 => ⟨fun e => h.ne (congrArg Sigma.fst e), Or.inl ⟨h, h1⟩⟩

variable [NeZero N] {w : (Σ i, L i) → ℝ} {t : (Σ i, L i) → (Σ i, L i) → ℝ}
  {m : (Σ i, L i) → (Σ i, L i) → ℕ}

omit [∀ i, Fintype (L i)] in
/-- The conflicts of a label with the copies of another one. -/
theorem sum_copies (hm : ∀ u v, m u v ≤ N ∧ (m u v : ℝ) = N * t u v)
    (symm : ∀ u v, t u v = t v u) (s : Fin k × Fin k → ZMod N) (u : Σ i, L i × ZMod N) {r : Fin k}
    (hr : r ≠ u.1) (a : L r) [∀ z : ZMod N, Decidable ((shifted m s).Adj u ⟨r, a, z⟩)] :
    ∑ z : ZMod N, (if (shifted m s).Adj u ⟨r, a, z⟩ then (1 : ℝ) else 0) =
      N * t ⟨u.1, u.2.1⟩ ⟨r, a⟩ := by
  rcases lt_or_gt_of_ne hr with h | h
  · rw [symm, ← (hm _ _).2, ← sum_left (hm ⟨r, a⟩ ⟨u.1, u.2.1⟩).1 u.2.2 (s (r, u.1))]
    refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    rw [SimpleGraph.adj_comm]
    exact shifted_adj h
  · rw [← (hm _ _).2, ← sum_right (hm ⟨u.1, u.2.1⟩ ⟨r, a⟩).1 u.2.2 (s (u.1, r))]
    exact sum_congr rfl fun z _ => if_congr (shifted_adj h) rfl rfl

omit [∀ i, Fintype (L i)] in
/-- The pairs `i < j` of rows. -/
theorem free_univ (x : ∀ i, L i) : free t univ x =
    ∏ p : Fin k × Fin k, if p.1 < p.2 then 1 - t ⟨p.1, x p.1⟩ ⟨p.2, x p.2⟩ else 1 := by
  unfold free Transversals.pairProduct
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => prod_filter (fun j => i < j) _

/-- **Rational conflict probabilities.** -/
theorem fractional_bound (hk : RowBound k) (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ i, ∑ a, w ⟨i, a⟩ = 1)
    (ht : Fractional w t) (hN : ∀ u v, m u v ≤ N ∧ (m u v : ℝ) = N * t u v) :
    2 / 2 ^ k ≤ mean w (free t univ) := by
  classical
  have N0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let w' : (Σ i, L i × ZMod N) → ℝ := fun v => w ⟨v.1, v.2.1⟩ / N
  -- the factor of a pair of rows
  let g (x : ∀ i, L i × ZMod N) (p : Fin k × Fin k) (z : ZMod N) : ℝ :=
    if p.1 < p.2 ∧ ((x p.2).2 - (x p.1).2 + z).val < m ⟨p.1, (x p.1).1⟩ ⟨p.2, (x p.2).1⟩
      then 0 else 1
  -- the bound for each graph
  have each : ∀ s : Fin k × Fin k → ZMod N,
      2 / 2 ^ k ≤ ∑ x : ∀ i, L i × ZMod N, (∏ i, w' ⟨i, x i⟩) * ∏ p, g x p (s p) := by
    intro s
    refine (hk (fun i => L i × ZMod N) w' (fun v => div_nonneg (h0 _) N0.le) (fun i => ?_)
      (shifted m s) fun u => ?_).trans_eq ?_
    · rw [Fintype.sum_prod_type, ← h1 i]
      refine sum_congr rfl fun a _ => ?_
      change ∑ _z : ZMod N, w ⟨i, a⟩ / N = _
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ N0.ne']
    · refine le_trans (le_of_eq ?_) (ht.degree ⟨u.1, u.2.1⟩)
      rw [sum_filter, Fintype.sum_sigma, Fintype.sum_sigma]
      refine sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      by_cases hr : r = u.1
      · rw [ht.row _ _ hr.symm, mul_zero]
        exact sum_eq_zero fun z _ => ite_eq_right fun h => h.1 hr
      · have h := sum_copies hN ht.symm s u hr a
        have e : ∀ z : ZMod N,
            (if r ≠ u.1 ∧ (shifted m s).Adj u ⟨r, a, z⟩ then w' ⟨r, a, z⟩ else 0) =
              w ⟨r, a⟩ / N * if (shifted m s).Adj u ⟨r, a, z⟩ then 1 else 0 := fun z => by
          simp only [hr, ne_eq, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero, w']
        refine (sum_congr rfl fun z _ => e z).trans ?_
        rw [← mul_sum, h]
        field_simp
    · rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i j, i ≠ j → ¬(shifted m s).Adj ⟨i, x i⟩ ⟨j, x j⟩
      · rw [ite_eq_left hx, prod_eq_one fun p _ => ite_eq_right fun h =>
          hx p.1 p.2 h.1.ne ((shifted_adj h.1).mpr h.2), mul_one]
      · rw [ite_eq_right hx]
        push Not at hx
        obtain ⟨i, j, hij, h⟩ := hx
        have : ∃ p : Fin k × Fin k, g x p (s p) = 0 := by
          rcases lt_or_gt_of_ne hij with h2 | h2
          · exact ⟨(i, j), ite_eq_left ⟨h2, (shifted_adj h2).mp h⟩⟩
          · exact ⟨(j, i), ite_eq_left ⟨h2, (shifted_adj h2).mp h.symm⟩⟩
        obtain ⟨p, hp⟩ := this
        rw [prod_eq_zero (mem_univ p) hp, mul_zero]
  -- the mean over the shifts
  have average : ∀ x : ∀ i, L i × ZMod N, ∑ s : Fin k × Fin k → ZMod N, ∏ p, g x p (s p) =
      (N : ℝ) ^ Fintype.card (Fin k × Fin k) * free t univ fun i => (x i).1 := by
    intro x
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) (g x), free_univ, ← card_univ,
      ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.1 < p.2
    · simp only [g, hp, true_and, ite_true]
      rw [sum_shift (hN _ _).1, (hN _ _).2]
      ring
    · simp only [g, hp, false_and, ite_false]
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  -- the copies of the labels
  have copies : ∑ x : ∀ i, L i × ZMod N, (∏ i, w' ⟨i, x i⟩) * free t univ (fun i => (x i).1) =
      mean w (free t univ) := by
    let E : (∀ i, L i × ZMod N) ≃ (∀ i, L i) × (Fin k → ZMod N) :=
      ⟨fun x => (fun i => (x i).1, fun i => (x i).2), fun q i => (q.1 i, q.2 i), fun _ => rfl,
        fun _ => rfl⟩
    rw [Fintype.sum_equiv E _ (fun q => (∏ i, w ⟨i, q.1 i⟩) / N ^ k * free t univ q.1) fun x => by
      simp only [w', prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    change ∑ _z : Fin k → ZMod N, (∏ i, w ⟨i, y i⟩) / (N : ℝ) ^ k * free t univ y = _
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin k × Fin k → ZMod N))) => each s
  rw [sum_comm, sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul] at h
  simp only [← mul_sum, average, mul_left_comm _ ((N : ℝ) ^ _), copies] at h
  push_cast at h
  exact le_of_mul_le_mul_left h (by positivity)

end NestedHalves
