import Weight.FinalInputs
import Weight.Main

/-! # Indexing the scalar bounds by the number of remaining rows -/

open Neutral
noncomputable section
namespace Weight.Final

def ref (r : ℝ) (m : ℕ) := 1-r+del r m

def rho : ℕ → ℝ
  | 1 => 54/100
  | 2 => 29/100
  | 3 => 21/100
  | 4 => 17/100
  | _ => 21/1000

def cap (m : ℕ) : ℝ := if m ≤ 1 then 0 else if m ≤ 4 then 4/10 else 137/100

def source (m : ℕ) : ℝ := if m ≤ 5 then 9/10 else 54/100

def totalCap : ℕ → ℝ
  | 1 => 0
  | 2 => 9/10
  | 3 => 142/100
  | 4 => 1628/1000
  | 5 => 17112/10000
  | _ => 1814/1000

theorem cap_bounds (m : ℕ) : 0 ≤ cap m ∧ cap m ≤ 137/100 := by
  unfold cap
  split_ifs <;> norm_num

theorem source_nonneg (m : ℕ) : 0 ≤ source m := by unfold source; split <;> norm_num

theorem total_le (m : ℕ) : totalCap m ≤ 1814/1000 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => norm_num [totalCap]

theorem total_step {m : ℕ} (hm : 1 ≤ m) :
    4/10*(totalCap m + cap m) + source (m+1) ≤ totalCap (m+1) := by
  match m with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 => norm_num [cap, totalCap, source]
  | k+6 => norm_num [cap, totalCap, source, show ¬k+6 ≤ 1 by omega,
      show ¬k+6 ≤ 4 by omega, show ¬k+6+1 ≤ 5 by omega]

theorem rho_low (m : ℕ) : 21/1000 ≤ rho m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | _+5 => norm_num [rho]

theorem rho_step {m : ℕ} (hm : 1 ≤ m) :
    ∃ l M, FloorCase l M (rho (m+1)) ∧ l ≤ rho m := by
  match m with
  | 0 => omega
  | 1 => exact ⟨_, _, Or.inr (Or.inl ⟨rfl,rfl,rfl⟩), le_rfl⟩
  | 2 => exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)), le_rfl⟩
  | 3 => exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)), le_rfl⟩
  | k+4 => exact ⟨_, _, Or.inl ⟨rfl,rfl,rfl⟩, rho_low _⟩

structure Range (r z : ℝ) : Prop where
  pos : 0 < r
  hi : r ≤ 63/100
  low : 2173/10000 ≤ z
  high : z ≤ 2204/10000
  eq : z = 1/act r

variable {r z : ℝ}

theorem range_act (hl : 627973/1000000 ≤ r) (hu : r ≤ 63/100) : Range r (1/act r) := by
  have hr : 0 < r := by linarith
  have ht := act_pos hr (by linarith)
  refine ⟨hr, hu, ?_, ?_, rfl⟩
  · exact le_trans (b := 1/act (63/100)) (by norm_num [act])
      (one_div_le_one_div_of_le ht (act_mono hr.le hu (by norm_num)))
  · exact le_trans (one_div_le_one_div_of_le (act_pos (by norm_num) (by norm_num))
      (act_mono (by norm_num) hl (by linarith))) (by norm_num [act])

namespace Range

theorem zpos (h : Range r z) : 0 < z := by linarith [h.low]

theorem ref_low (h : Range r z) (m : ℕ) : 37/100 ≤ ref r m := by
  unfold ref
  linarith [h.hi, del_pos h.pos m]

theorem ref_pos (h : Range r z) (m : ℕ) : 0 < ref r m := by linarith [h.ref_low m]

theorem rec_eq (h : Range r z) (m : ℕ) : ref r (m+1) = 1-1/(1+z+ref r m) := by
  have hr := h.pos
  have h1 : 0 < 1-r := by linarith [h.hi]
  have e : 1+z+ref r m = 1/r+del r m := by
    rw [h.eq, act, ref]
    field_simp
    ring
  have hd := del_pos hr m
  rw [e, ref, del]
  field_simp
  ring

theorem ref_one (h : Range r z) : ref r 1 = 1-1/(z+2) := by
  rw [h.rec_eq 0, show ref r 0 = 1 by simp [ref, del], show 1+z+1 = z+2 by ring]

theorem rho_le (h : Range r z) (m : ℕ) : rho m ≤ ref r m := by
  match m with
  | 1 =>
    have hv := h.zpos
    rw [h.ref_one, rho, le_sub_comm, div_le_iff₀ (by positivity)]
    linarith [h.low]
  | 0 | 2 | 3 | 4 | _+5 =>
    exact le_trans (by norm_num [rho]) (h.ref_low _)

private theorem step (h : Range r z) {m : ℕ} {u v : ℝ} (hu : ref r m ≤ u)
    (hv : 1-1/(1+2204/10000+u) ≤ v) : ref r (m+1) ≤ v := by
  rw [h.rec_eq]
  have := h.ref_pos m
  have := h.zpos
  refine le_trans (sub_le_sub_left (one_div_le_one_div_of_le ?_ ?_) 1) hv
  · linarith [h.ref_pos m]
  · linarith [h.high]

theorem bounds (h : Range r z) : ref r 1 ≤ 55/100 ∧ ref r 2 ≤ 436/1000 ∧
    ref r 3 ≤ 396/1000 ∧ ref r 4 ≤ 382/1000 ∧ ref r 5 ≤ 376/1000 ∧ ref r 6 ≤ 374/1000 := by
  have b0 : ref r 0 ≤ 1 := by simp [ref, del]
  have b1 : ref r 1 ≤ 54964/100000 := h.step b0 (by norm_num)
  have b2 : ref r 2 ≤ 43505/100000 := h.step b1 (by norm_num)
  have b3 : ref r 3 ≤ 39594/100000 := h.step b2 (by norm_num)
  have b4 : ref r 4 ≤ 38132/100000 := h.step b3 (by norm_num)
  have b5 : ref r 5 ≤ 37568/100000 := h.step b4 (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h.step b5 (by norm_num)⟩

theorem anti (h : Range r z) : Antitone (ref r) :=
  fun _ _ hle => add_le_add le_rfl (del_anti h.pos (by linarith [h.hi]) hle)

theorem budget (h : Range r z) {m : ℕ} (hm : 1 ≤ m) :
    ∃ X, Budget (ref r (m+1)) (ref r m) (source (m+1)) X := by
  obtain ⟨b1,b2,_,_,b5,b6⟩ := h.bounds
  by_cases he : m+1 ≤ 5
  · exact ⟨_, Or.inl ⟨(h.anti (by omega : 2 ≤ m+1)).trans b2, (h.anti hm).trans b1,
      ite_eq_left he, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨(h.anti (by omega : 6 ≤ m+1)).trans b6,
      (h.anti (by omega : 5 ≤ m)).trans (by linarith), ite_eq_right he, rfl⟩⟩

theorem cap_le (h : Range r z) {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : rho m ≤ x) :
    f z (ref r m) x ≤ cap m := by
  have hx' := (rho_low m).trans hx
  rw [f, div_le_iff₀ (by linarith [h.low])]
  obtain ⟨_,b2,b3,b4,b5,_⟩ := h.bounds
  match m with
  | 0 | 1 => omega
  | 2 | 3 | 4 => norm_num [rho, cap] at hx ⊢; linarith [h.low]
  | k+5 =>
    rw [cap, ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith [h.low, (h.anti (by omega : 5 ≤ k+5)).trans b5]

end Range
end Weight.Final
