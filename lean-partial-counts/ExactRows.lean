import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Fixed-size weighted independent transversals. Every set is counted once. -/
open Finset
noncomputable section
namespace ExactRows
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

structure System (V : Type) [Fintype V] (n : ℕ) where
  row : V → Fin n
  w : V → ℝ
  pos : ∀ x, 0 ≤ w x
  mass : ∀ i, ∑ x : V, (if row x = i then w x else 0) = 2
  edge : V → V → Prop
  sym : ∀ {x y}, edge x y → edge y x
  cross : ∀ {x y}, edge x y → row x ≠ row y

namespace System
variable (G : System V n)
open scoped Classical

def load (x : V) := ∑ y : V, if G.edge x y then G.w y else 0
def ok (x y : V) := G.row x ≠ G.row y ∧ ¬ G.edge x y
def sets (k : ℕ) := (univ : Finset (Finset V)).filter fun (s : Finset V) =>
  s.card = k ∧ (s : Set V).Pairwise G.ok
def ext (s : Finset V) := univ.filter fun y => ∀ x ∈ s, G.ok x y
def T (k : ℕ) := ∑ s ∈ G.sets k, ∏ x ∈ s, G.w x

omit [DecidableEq V] in
lemma total : ∑ x, G.w x = 2 * n := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => G.mass i)
  rw [sum_comm] at h
  simpa [mul_comm] using h

omit [DecidableEq V] in
lemma memS {s : Finset V} {k} : s ∈ G.sets k ↔
    s.card = k ∧ (s : Set V).Pairwise G.ok := by simp [sets]

lemma mark (k : ℕ) (f : Finset V → V → ℝ) :
    (∑ s ∈ G.sets (k+1), (∏ x ∈ s, G.w x) * ∑ y ∈ s, f s y) =
    ∑ s ∈ G.sets k, (∏ x ∈ s, G.w x) *
      ∑ y ∈ G.ext s, G.w y * f (insert y s) y := by
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩)
    (fun b _ => ⟨insert b.2 b.1, b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,y⟩ h
    obtain ⟨hs,hy⟩ := mem_sigma.mp h
    dsimp only at hs hy
    obtain ⟨hc,hp⟩ := G.memS.mp hs
    refine mem_sigma.mpr ⟨G.memS.mpr ⟨by simp [card_erase_of_mem hy,hc],
      hp.mono (fun _ hz => (mem_erase.mp hz).2)⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro x hx
    exact hp (mem_erase.mp hx).2 hy (mem_erase.mp hx).1
  · rintro ⟨s,y⟩ h
    obtain ⟨hs,hy⟩ := mem_sigma.mp h
    dsimp only at hs hy
    obtain ⟨hc,hp⟩ := G.memS.mp hs
    have e : ∀ x ∈ s, G.ok x y := (mem_filter.mp hy).2
    have ny : y ∉ s := fun h => (e y h).1 rfl
    refine mem_sigma.mpr ⟨G.memS.mpr ⟨by simp [ny,hc], ?_⟩, mem_insert_self ..⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact False.elim (hab rfl)
    · exact ⟨(e b hb).1.symm, fun h => (e b hb).2 (G.sym h)⟩
    · exact e a ha
    · exact hp ha hb hab
  · rintro ⟨s,y⟩ h
    have hy : y ∈ s := (mem_sigma.mp h).2
    simp [insert_erase hy]
  · rintro ⟨s,y⟩ h
    have e : ∀ x ∈ s, G.ok x y := (mem_filter.mp (mem_sigma.mp h).2).2
    have ny : y ∉ s := fun h => (e y h).1 rfl
    simp [ny]
  · rintro ⟨s,y⟩ h
    have hy : y ∈ s := (mem_sigma.mp h).2
    simp only [insert_erase hy, ← mul_assoc, prod_erase_mul _ _ hy]

lemma empty_sets : G.sets 0 = {∅} := by
  apply Finset.ext
  intro s
  rw [G.memS, mem_singleton, card_eq_zero]
  exact ⟨And.left, fun h => ⟨h, by simp [h]⟩⟩

lemma zero : G.T 0 = 1 := by
  have h := G.empty_sets
  simp [T,h]

lemma step (k : ℕ) : ((k:ℝ)+1) * G.T (k+1) =
    ∑ s ∈ G.sets k, (∏ x ∈ s, G.w x) * ∑ y ∈ G.ext s, G.w y := by
  have h := G.mark k (fun _ _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [← h, T, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [(G.memS.mp hs).1, Nat.cast_add, Nat.cast_one, mul_comm]

lemma one : G.T 1 = 2 * n := by
  have h := G.empty_sets
  simpa [h, ext, G.total] using G.step 0

def loss (s : Finset V) (x : V) :=
  ∑ z : V, if G.edge x z ∧ ∀ y ∈ s, G.row z ≠ G.row y then G.w z else 0

lemma available (s : Finset V) :
    2 * (n:ℝ) - 2 * s.card - ∑ x ∈ s, G.loss s x ≤ ∑ y ∈ G.ext s, G.w y := by
  rw [← G.total, sub_le_iff_le_add, sub_le_iff_le_add]
  have h : 2 * (s.card:ℝ) = ∑ x ∈ s, ∑ z : V, if G.row z = G.row x then G.w z else 0 := by
    simp [G.mass, mul_comm]
  rw [h, ext, sum_filter, sum_comm (s := s) (t := univ)]
  unfold loss
  rw [sum_comm (s := s) (t := univ), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hz := G.pos z
  split_ifs with he
  · apply le_add_of_le_of_nonneg
    · apply le_add_of_nonneg_right
      exact sum_nonneg fun x _ => by split <;> simp [hz]
    · exact sum_nonneg fun x _ => by split <;> simp [hz]
  · by_cases hr : ∀ y ∈ s, G.row z ≠ G.row y
    · push Not at he
      obtain ⟨x,hx,hx'⟩ := he
      have ex : G.edge x z := by by_contra hn; exact hx' ⟨(hr x hx).symm, hn⟩
      apply le_add_of_le_of_nonneg
      · rw [zero_add]
        exact le_trans (by rw [ite_eq_left ⟨ex,hr⟩] : G.w z ≤ if G.edge x z ∧ ∀ y ∈ s,
          G.row z ≠ G.row y then G.w z else 0)
          (single_le_sum (f := fun x => if G.edge x z ∧ ∀ y ∈ s, G.row z ≠ G.row y
            then G.w z else 0) (fun _ _ => by split <;> simp [hz]) hx)
      · exact sum_nonneg fun x _ => by split <;> simp [hz]
    · push Not at hr
      obtain ⟨x,hx,hx'⟩ := hr
      apply le_add_of_nonneg_of_le
      · rw [zero_add]; exact sum_nonneg fun x _ => by split <;> simp [hz]
      · simpa [hx'] using single_le_sum (f := fun y => if G.row z = G.row y then G.w z else 0)
          (fun _ _ => by split <;> simp [hz]) hx

lemma loss_le (s : Finset V) (x : V) : G.loss s x ≤ G.load x := by
  refine sum_le_sum fun z _ => ?_
  have := G.pos z
  by_cases h : G.edge x z
  · rw [ite_eq_left h]; split <;> simp [*]
  · simp [h]

lemma greedy {d : ℝ} (hd : ∀ x, G.load x ≤ d) (k : ℕ) :
    (2 * (n:ℝ) - 2*k - k*d) * G.T k ≤ ((k:ℝ)+1) * G.T (k+1) := by
  rw [G.step, T, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun x _ => G.pos x)
  apply le_trans _ (G.available s)
  have h := sum_le_sum (s := s) (fun x _ => (G.loss_le s x).trans (hd x))
  rw [sum_const, nsmul_eq_mul, (G.memS.mp hs).1] at h
  rw [(G.memS.mp hs).1]
  exact sub_le_sub_left h _

def ringValue (n k : ℕ) : ℝ :=
  2 * (n:ℝ) / (2*n-k) * (Nat.choose (2*n-k) k : ℝ)

lemma ratio {k : ℕ} (hk : k < n) :
    (2*(n:ℝ)-k-1) * ((k:ℝ)+1) * ringValue n (k+1) =
    (2*(n:ℝ)-2*k) * (2*n-2*k-1) * ringValue n k := by
  let m := 2*n-(k+1)
  have hm : m + 1 = 2*n-k := by unfold m; omega
  have hm' : (m:ℝ) = 2*(n:ℝ)-k-1 := by
    unfold m
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m k)
  have b := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq m k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m)] at a
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m+1)] at b
  push_cast at a b
  unfold ringValue
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : 2*(n:ℝ)-k = m+1 := by linarith
  have hr : 2*(n:ℝ)-2*k = (m:ℝ)+1-k := by linarith
  have ht : 2*(n:ℝ)-2*k-1 = (m:ℝ)-k := by linarith
  rw [Nat.cast_add, Nat.cast_one, ← hm, ht, hr,
      show 2*(n:ℝ)-(k+1) = m by linarith, ← hm', hq]
  calc
    _ = 2*(n:ℝ) * ((m.choose (k+1):ℝ) * (k+1)) := by field_simp; ring
    _ = 2*(n:ℝ) * ((m.choose k:ℝ) * (m-k)) := by rw [a]
    _ = 2*(n:ℝ) * ((m.choose k:ℝ) * (m+1)) * (m-k) / (m+1) := by field_simp
    _ = _ := by rw [b]; ring

/-- The ring bound at every requested size under a size-dependent load cap. -/
theorem sparse {k : ℕ} (hn : 0 < n) (hk : k ≤ n) {d : ℝ}
    (hd : ∀ x, G.load x ≤ d) (h1 : d ≤ 1)
    (cap : (2*(n:ℝ)-k)*d ≤ 2*((n:ℝ)-k+1)) :
    ringValue n k ≤ G.T k := by
  induction k with
  | zero =>
    rw [G.zero]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp [ringValue, div_self (by positivity : 2*(n:ℝ) ≠ 0)]
  | succ k ih =>
    push_cast at cap
    have kn : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
    have prev := ih (by omega) (by linarith)
    have hpos : 0 < 2*(n:ℝ)-k-1 := by linarith
    have hR : 0 ≤ ringValue n k := by
      unfold ringValue
      have : 0 < 2*(n:ℝ)-k := by linarith
      positivity
    have hc : (2*(n:ℝ)-2*k)*(2*n-2*k-1) ≤
        (2*n-k-1)*(2*n-2*k-k*d) := by
      nlinarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) k)]
    apply le_of_mul_le_mul_left _ (mul_pos hpos (by positivity : 0 < (k:ℝ)+1))
    rw [ratio (by omega), mul_assoc (2*(n:ℝ)-k-1)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hR
      _ ≤ (2*(n:ℝ)-k-1)*(2*n-2*k-k*d) * G.T k :=
        mul_le_mul_of_nonneg_left prev
          (le_trans (mul_nonneg (by linarith) (by linarith)) hc)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (G.greedy hd k) hpos.le

lemma singleton_sum (f : Finset V → ℝ) :
    (∑ s ∈ G.sets 1, (∏ x ∈ s, G.w x) * f s) = ∑ x, G.w x * f {x} := by
  have h := G.empty_sets
  have e := G.mark 0 (fun s _ => f s)
  rw [h] at e
  simp only [sum_singleton, prod_empty, one_mul, insert_empty_eq, sum_const,
    nsmul_eq_mul] at e
  have he : G.ext ∅ = univ := by ext; simp [ext]
  rw [he] at e
  rw [← e]
  refine sum_congr rfl fun s hs => ?_
  simp [(G.memS.mp hs).1]

omit [DecidableEq V] in
lemma other (x z : V) (h : G.edge x z) :
    (∑ y : V, if G.row y ≠ G.row x ∧ G.row y ≠ G.row z then G.w y else 0) =
      2 * (n:ℝ) - 4 := by
  have hc := G.cross h
  have eq : ∀ y, (if G.row y ≠ G.row x ∧ G.row y ≠ G.row z then G.w y else 0) =
      G.w y - (if G.row y = G.row x then G.w y else 0) -
        (if G.row y = G.row z then G.w y else 0) := by
    intro y
    by_cases h : G.row y = G.row x
    · simp [h, hc]
    by_cases h' : G.row y = G.row z
    · simp [h', Ne.symm hc]
    · simp [h,h']
  simp_rw [eq]
  rw [sum_sub_distrib, sum_sub_distrib, G.total, G.mass, G.mass]
  ring

/-- Directed conflict mass. Each unordered edge contributes twice. -/
def E := ∑ x, G.w x * G.load x

lemma two :
    (2*(n:ℝ)-2)*(2*n) - G.E ≤ 2 * G.T 2 := by
  have h := G.step 1
  rw [G.singleton_sum] at h
  norm_num at h
  rw [h, show (2*(n:ℝ)-2)*(2*n) = (∑ x, G.w x) * (2*n-2) by rw [G.total, mul_comm],
    E, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (G.pos x)
  have a := G.available {x}
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at a
  exact le_trans (sub_le_sub_left (G.loss_le {x} x) _) a

lemma pair_loss :
    (∑ s ∈ G.sets 2, (∏ x ∈ s, G.w x) * ∑ y ∈ s, G.loss s y) ≤
      G.E * (2*(n:ℝ)-4) := by
  rw [G.mark 1 G.loss, G.singleton_sum]
  calc
    _ ≤ ∑ x : V, ∑ y : V, ∑ z : V, G.w y * (if G.edge y z then G.w z else 0) *
        (if G.row x ≠ G.row y ∧ G.row x ≠ G.row z then G.w x else 0) := by
      refine sum_le_sum fun x _ => ?_
      rw [ext, sum_filter, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have px := G.pos x
      have py := G.pos y
      split
      next hy =>
        unfold loss
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have hxy := (hy x (mem_singleton_self x)).1
        have pz := G.pos z
        by_cases h : G.edge y z ∧ ∀ a ∈ insert y ({x} : Finset V), G.row z ≠ G.row a
        · have hxz := (h.2 x (by simp)).symm
          rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left ⟨hxy,hxz⟩]; exact le_of_eq (by ring)
        · rw [ite_eq_right h, mul_zero, mul_zero]
          split_ifs <;> positivity
      next =>
        rw [mul_zero]
        exact sum_nonneg fun z _ => by
          have pz := G.pos z
          split_ifs <;> positivity
    _ = _ := by
      rw [sum_comm, E, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm, load, mul_sum, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum]
      by_cases h : G.edge y z
      · rw [G.other y z h]
      · simp [h]

/-- Three occupied rows. The deficit correction uses only total conflict mass. -/
theorem three_deficit (hn : 3 ≤ n) :
    ringValue n 3 + (2*(n:ℝ)-4)*(n-G.E/2) ≤ G.T 3 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := G.two
  have h3 := G.step 2
  have hL := G.pair_loss
  have h : (2*(n:ℝ)-4) * G.T 2 - G.E*(2*(n:ℝ)-4) ≤
      ((↑(2:ℕ) : ℝ) + 1) * G.T 3 := by
    rw [h3]
    apply le_trans (sub_le_sub_left hL _)
    rw [T, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun s hs => ?_
    have a := G.available s
    rw [(G.memS.mp hs).1] at a
    rw [show 2 * (↑(2:ℕ) : ℝ) = 4 by norm_num] at a
    rw [mul_comm (2*(n:ℝ)-4), ← mul_sub]
    exact mul_le_mul_of_nonneg_left a (prod_nonneg fun x _ => G.pos x)
  norm_num at h
  have r : ringValue n 3 = 2*(n:ℝ)*(2*n-4)*(2*n-5)/6 := by
    have r0 : ringValue n 0 = 1 := by
      simp [ringValue, div_self (by linarith : 2*(n:ℝ) ≠ 0)]
    have r1 := ratio (n := n) (k := 0) (by omega)
    have r2 := ratio (n := n) (k := 1) (by omega)
    have r3 := ratio (n := n) (k := 2) (by omega)
    rw [r0] at r1
    norm_num at r1 r2 r3
    have e1 : ringValue n 1 = 2*(n:ℝ) := by
      apply mul_left_cancel₀ (by linarith : 2*(n:ℝ)-1 ≠ 0)
      linarith
    rw [e1] at r2
    have e2 : ringValue n 2 = (n:ℝ)*(2*n-3) := by
      apply mul_left_cancel₀ (by linarith : 2*(n:ℝ)-2 ≠ 0)
      linarith
    rw [e2] at r3
    apply mul_left_cancel₀ (by linarith : 2*(n:ℝ)-3 ≠ 0)
    linarith
  rw [r]
  linarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2*(n:ℝ)-4)]

theorem three_average (hn : 3 ≤ n) (h : G.E ≤ 2*n) :
    ringValue n 3 ≤ G.T 3 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith)))
    (G.three_deficit hn)

/-- The k = 3 inequality of Theorem 1 under its original load hypothesis. -/
theorem three (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    ringValue n 3 ≤ G.T 3 := by
  apply G.three_average hn
  rw [← G.total]
  exact sum_le_sum fun x _ => by simpa using mul_le_mul_of_nonneg_left (hd x) (G.pos x)

/-- Boundary value for three rows. -/
theorem boundary : ringValue 3 3 = 2 := by
  unfold ringValue
  rw [show Nat.choose (2*3-3) 3 = 1 by decide]
  norm_num

end System
end ExactRows
