import Dual
noncomputable section
namespace Six
open Finset
variable {R : Type*} [DecidableEq R]

def shape (o : R) (P : Finset R) (a b c : ℝ) (i : R) :=
  if i = o then a else if i ∈ P then b else c

lemma split_sum (T : Finset R) (o : R) (P : Finset R) (f : ℝ → ℝ) (a b c : ℝ) :
    (∑ i ∈ T, f (shape o P a b c i)) =
    (if o ∈ T then f a else 0) + ((T.erase o ∩ P).card:ℝ)*f b +
      (((T.erase o).card:ℝ)-(T.erase o ∩ P).card)*f c := by
  have he : (∑ i ∈ T, f (shape o P a b c i)) = (if o ∈ T then f a else 0) +
      ∑ i ∈ T.erase o, f (shape o P a b c i) := by
    by_cases h : o ∈ T
    · rw [ite_eq_left h,sum_erase_eq_sub h]
      simp [shape]
    · rw [ite_eq_right h,erase_eq_of_notMem h,zero_add]
  rw [he, sum_congr (s₂ := T.erase o) rfl (fun i hi ↦
    show f (shape o P a b c i) = (if i ∈ P then f b - f c else 0) + f c by
      simp only [shape,ite_eq_right (mem_erase.mp hi).1]
      split <;> ring),sum_add_distrib,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,show (T.erase o).filter (· ∈ P) = T.erase o ∩ P by ext; simp [and_assoc]]
  ring

/-- j records the exceptional row and k the other marked rows among pinned indices. -/
def Corner (N K : ℕ) (a b c D B : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ ∀ n j k : ℕ, 2 ≤ n → j ≤ 1 → k ≤ K → n+j+k ≤ N →
    let r := D - (j*a + k*b + ((N:ℝ)-n-j-k)*c)
    0 < r ∧ j*(1/a) + k*(1/b) + ((N:ℝ)-n-j-k)*(1/c) + n*(n-1:ℝ)/r ≤ B

lemma corner {A P : Finset R} (o : R) {N K : ℕ} (hc : A.card = N) (hp : P.card ≤ K)
    {a b c D B : ℝ} (h : Corner N K a b c D B) :
    Safe A (shape o P a b c) D B := by
  obtain ⟨ha,hb,hc',h⟩ := h
  refine ⟨fun i _ ↦ by unfold shape; split_ifs <;> assumption,?_⟩
  intro T ht n hn he
  let k := (T.erase o ∩ P).card
  have hk : k ≤ K := (card_le_card inter_subset_right).trans hp
  have ht' : k ≤ (T.erase o).card := card_le_card inter_subset_left
  have hid := split_sum T o P id a b c
  simp only [id_eq] at hid
  rw [hid]
  rw [split_sum T o P (fun z ↦ 1/z) a b c]
  by_cases ho : o ∈ T
  · have eq : n + 1 + (T.erase o).card = N := by
      rw [card_erase_of_mem ho]; have := card_pos.mpr ⟨o,ho⟩; omega
    have e : (N:ℝ) = n + 1 + ((T.erase o).card:ℝ) := by exact_mod_cast eq.symm
    have hh := h n 1 k hn le_rfl hk (by omega)
    simp only [ite_eq_left ho,Nat.cast_one,one_mul,e,show (n:ℝ)+1+(T.erase o).card-n-1 =
      (T.erase o).card by ring] at hh ⊢
    exact hh
  · have eq : n + (T.erase o).card = N := by rw [erase_eq_of_notMem ho]; omega
    have e : (N:ℝ) = n + ((T.erase o).card:ℝ) := by exact_mod_cast eq.symm
    have hh := h n 0 k hn (by decide) hk (by omega)
    simp only [ite_eq_right ho,Nat.cast_zero,zero_mul,sub_zero,e,add_sub_cancel_left] at hh ⊢
    exact hh

set_option maxHeartbeats 1500000
local macro "vertex" : tactic => `(tactic| (
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  intro n j k hn hj hk h
  have hn' : n ≤ 6 := by omega
  interval_cases j <;> interval_cases k <;> interval_cases n <;>
    first | omega | norm_num))

lemma zero : Corner 6 2 5 5 5 30 1 := by vertex
lemma half : Corner 6 2 (7/2) (11/2) (11/2) (65/2) 1 := by vertex
lemma end0 : Corner 6 1 4 4 6 32 1 := by vertex
lemma end1 : Corner 6 1 (13/4) (21/4) (23/4) 33 1 := by vertex
lemma off0 : Corner 6 2 6 4 6 32 1 := by vertex
lemma off1 : Corner 6 2 (9/2) (9/2) (13/2) (69/2) 1 := by vertex
lemma high0 : Corner 5 0 6 6 6 31 (1-1/3) := by vertex
lemma high1 : Corner 5 0 8 8 8 40 (1-1/2) := by vertex
