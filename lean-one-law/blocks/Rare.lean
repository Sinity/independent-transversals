import Local

/-!
# The bad events are rare
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Cst
variable (a : Cst)

lemma p1 : a.p ≤ 1 := by
  have h1 := a.ξr 0 1 one_pos
  have h2 := a.ξ1 1 a.k1
  have h3 := a.ξ0 0
  have h4 := a.K'1
  have h5 := a.H1
  have h6 := a.p0
  have h7 := a.ε0
  have : 0 ≤ a.ε * (2 * (a.H * a.K') + 2) := by positivity
  have : 0 ≤ a.ξ 0 * (2 * a.K' + 1) := by positivity
  have h8 : (1 : ℝ) ≤ 3 ^ a.k * (a.H * a.K' + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [mul_nonneg (by linarith : 0 ≤ a.H) (by linarith : 0 ≤ a.K')])
  have h9 := mul_le_mul_of_nonneg_left h8 h6
  rw [← mul_assoc] at h9
  linarith

lemma kap_le {i : ℕ} (hi : i ≤ a.T) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    a.kap i θ ≤ 3 / (2 * a.D) := by
  have h := a.kap_T (Nat.zero_le _) hi h0 h1
  have : a.kap 0 θ = 1 / (2 * a.D) := by
    unfold kap σ; simp
  rw [this] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- numbers for the tails -/
structure Rare (a : Cst) (nJ : ℕ) where
  (τ₁ τ₂ τ₃ p₀ : ℝ)
  m : ℕ
  h1 : 0 ≤ τ₁
  h2 : 0 ≤ τ₂
  h3 : 0 ≤ τ₃
  s1 : τ₁ * (2 * (a.K * a.H) / a.D * (a.k * a.l)) ≤ 1
  s2 : τ₂ * (a.k * a.l * (a.K' + 1)) ≤ 1
  s3 : τ₃ * (a.k * a.l) ≤ 1
  b1 : a.k * (2 ^ a.k * ((4 * a.D) ^ a.k * ((nJ + 1) * (2 * Real.exp
    (τ₁ ^ 2 * (2 * (a.K * a.H) / a.D * (a.k * a.l)) * (a.K * a.H) - τ₁ * (a.lam * a.ε))))))
      ≤ p₀ / 3
  b2 : a.k * (4 * a.D * (a.T * Real.exp (τ₂ ^ 2 * (a.k * a.l * (a.K' + 1)) * (2 * (a.ε * a.D))
    - τ₂ * (a.ε ^ 2 * (a.ζ / 20) * a.D)))) ≤ p₀ / 3
  b3 : a.k * (4 * a.D * Real.exp (τ₃ ^ 2 * (a.k * a.l) * (3 * (a.p * a.D))
    - τ₃ * (a.ε * (a.p * a.D)))) ≤ p₀ / 3
  m1 : 1 ≤ m
  hm : (1 + 8 * a.k * a.D ^ 2) ^ 2 ≤ m
  small : 4 * (m : ℝ) ^ 2 * p₀ ≤ 1
  tiny : (1 + 4 * m * p₀) ^ m ≤ 1 + a.ε * ((1 / (2 * a.D)) ^ a.k * a.η₂ / (2 * a.K))

end Cst

namespace Proc
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Proc R V L J}
namespace Inv
variable {i : ℕ} {s : State R L} (I : P.Inv i s) (hi : i < P.a.T)

/-- the choices in one round -/
def sys (I : P.Inv i s) (hi : i ≤ P.a.T) : Sys V (R → L) := prodSys (P.q s i) I.q0 (I.q1 hi)

include I hi

lemma ratio_le {v : V} {r : R} (hr : r ∈ P.Bl v) (hρ : i < s.ρ r) {T : Finset R} (z y : R → L) :
    P.rat' s i v P.j₀ T z y ≤ P.a.K' := by
  have e0 := P.a.η0
  unfold rat'
  set d := P.S.M (s.A i ∩ P.Bl v ∪ P.act s i v) (P.φ v) ((s.A i ∩ P.Bl v).piecewise s.w y) with hd
  have h1 : d = 0 ∨ P.a.η₁ ≤ d := by
    rcases I.mode v with h | h
    · exact h _ (union_subset inter_subset_right (act_sub s i v)) _
    · right
      have h2 : P.act s i v = ∅ := by
        ext r'
        simp only [notMem_empty, iff_false]
        intro h'
        have := h r hr r' (act_sub s i v h')
        have := (mem_act.1 h').2
        omega
      have h3 : d = P.S.M (s.A i ∩ P.Bl v) (P.φ v) s.w := by
        rw [hd, h2, union_empty]
        exact P.S.M_congr _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
      rw [h3]; exact I.eta hr hρ.le
  rcases h1 with h1 | h1
  · rw [h1, div_zero]; linarith [P.a.K'1]
  · rw [div_le_iff₀ (by linarith)]
    refine le_trans (P.S.E_le_of fun y' => ?_) (P.a.KK.trans
      (mul_le_mul_of_nonneg_left h1 (by linarith [P.a.K'1])))
    rw [P.hj]; beta_reduce; rw [mul_one]; exact P.φK _ _

lemma vl_new_le (x : V → R → L) {r : R} (hr : i < s.ρ r) (t : L) :
    P.vl (P.step s i x) (i + 1) r t ≤ P.a.K' + 1 := by
  have hB : r ∈ P.Bl (P.β r) := mem_Bl.2 rfl
  have x1 : P.a.ξ (P.n (P.step s i x) (i + 1) (P.β r)) ≤ 1 :=
    P.a.ξ1 _ ((card_le_card sdiff_subset).trans (P.size _))
  have h := rat_new (P := P) (s := s) hi (x := x) (j := P.j₀) (singleton_subset_iff.2 hB)
    (z := update s.w r t) (z' := update (P.step s i x).w r t) fun r' hr' _ => by
      rw [mem_singleton.1 hr', update_self, update_self]
  rw [P.hj] at h
  unfold vl
  rw [h]
  refine add_le_add ?_ x1
  split_ifs with h'
  · have hη := I.eta hB hr.le
    unfold rat
    rw [div_le_iff₀ (I.M0 _)]
    refine le_trans (P.S.E_le_of fun y' => ?_) (P.a.KK.trans
      (mul_le_mul_of_nonneg_left hη (by linarith [P.a.K'1])))
    beta_reduce; rw [mul_one]; exact P.φK _ _
  · exact I.ratio_le hi hB hr _ _

/-- a load does not grow in the mean -/
lemma vl_mean (x : V → R → L) {r : R} (hr : i < s.ρ r) {t : L} (ht : s.c r t ≠ 0) :
    ∑ y, P.q s i (P.β r) y * P.vl (P.step s i (update x (P.β r) y)) (i + 1) r t
      ≤ P.vl s i r t := by
  have hrA : r ∉ s.A i := fun h => by have := State.mem_A.1 h; omega
  have h := I.ub_mean hi (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by norm_num)
    (v := P.β r) (j := P.j₀) (T := {r}) (singleton_subset_iff.2 (mem_Bl.2 rfl))
    (z := update s.w r t) (fun r' hr' => by
      rw [mem_singleton.1 hr', update_self]
      exact ⟨fun h => absurd h hrA, fun _ => ht⟩) (fun r' hr' => by
      have h1 := mem_inter.1 hr'
      have h2 := (mem_act.1 h1.2).2
      rw [mem_singleton.1 h1.1] at h2; omega) x
  simp only [vl_new hi _ hr]
  refine h.trans (le_of_eq ?_)
  unfold pot vl
  simp only [prod_const_one, mul_one, P.hj]

/-- the loads -/
lemma E2_pr {nJ : ℕ} (C : P.a.Rare nJ) {r : R} (hr : i ≤ s.ρ r) {t : L} (ht : s.c r t ≠ 0) {j : ℕ}
    (hj : i < j) (hjT : j < P.a.T) :
    (I.sys hi.le).Pr (fun x => P.QQ s i j r t + P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D
      < P.QN s i x j r t) ≤ Real.exp (C.τ₂ ^ 2 * (P.a.k * P.a.l * (P.a.K' + 1))
        * (2 * (P.a.ε * P.a.D)) - C.τ₂ * (P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D)) := by
  have K0 : 0 ≤ P.a.K' + 1 := by linarith [P.a.K'1]
  have l0 := P.a.l0
  let F : R → L → Prop := fun r' t' => s.ρ r' = j ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t'
  let G : V → (V → R → L) → ℝ := fun u x => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * P.vl (P.step s i x) (i + 1) r' t'
  let g : V → ℝ := fun u => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * P.vl s i r' t'
  have hG : ∀ x, ∑ u, G u x = P.QN s i x j r t := fun x => sum_fiberwise univ P.β _
  have hg : ∑ u, g u = P.QQ s i j r t := sum_fiberwise univ P.β _
  have g0 : 0 ≤ ∑ u, g u := sum_nonneg fun u _ => sum_nonneg fun r' _ => sum_nonneg fun t' _ =>
    mul_nonneg (ind_nonneg _) (I.vl0 _ _)
  have h := (I.sys hi.le).tail_seq P.rk P.inj ⟨fun _ => s.w⟩ (G := G)
    (s := P.a.k * P.a.l * (P.a.K' + 1)) (t := C.τ₂) (u := P.a.ε ^ 2 * (P.a.ζ / 20) * P.a.D)
    (g := g)
    (fun u x => sum_nonneg fun r' _ => sum_nonneg fun t' _ =>
      mul_nonneg (ind_nonneg _) (I.vl_new0 hi _ _)) (fun u x => ?_) (fun u x x' hx => ?_)
    (fun u x => ?_) C.h2 C.s2
  · simp only [hG] at h
    rw [hg] at h g0
    refine h.trans (Real.exp_le_exp.2 (sub_le_sub_right ?_ _))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (I.Q j r t hj.le hjT hr ht).trans ?_
    have z1 : P.a.zz i ≤ 1 := by
      unfold Cst.zz
      have := P.a.iε hi.le
      nlinarith [P.a.ζ0, P.a.ζ1]
    have := P.θ1 r t
    have e0 := P.a.ε0
    have d0 := P.a.D1
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- size
    calc G u x ≤ ∑ r' ∈ univ.filter (fun r' => P.β r' = u), P.a.l * (P.a.K' + 1) := by
          refine sum_le_sum fun r' _ => ?_
          by_cases h' : s.ρ r' = j
          · refine le_trans (sum_le_sum fun t' _ => ?_) (le_trans (le_of_eq (sum_mul _ _ _).symm)
              (mul_le_mul_of_nonneg_right (I.deg r t r' hr ht (by omega)) K0))
            exact mul_le_mul (ind_mono fun h => h.2) (I.vl_new_le hi x (by omega) t')
              (I.vl_new0 hi _ _) (ind_nonneg _)
          · refine le_trans (le_of_eq (sum_eq_zero fun t' _ => ?_)) (mul_nonneg l0 K0)
            rw [ind_false (fun h => h' h.1), zero_mul]
      _ = (P.Bl u).card * (P.a.l * (P.a.K' + 1)) := by rw [sum_const, nsmul_eq_mul]; rfl
      _ ≤ P.a.k * (P.a.l * (P.a.K' + 1)) := by
          have : ((P.Bl u).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size u
          exact mul_le_mul_of_nonneg_right this (mul_nonneg l0 K0)
      _ = _ := by ring
  · -- dependence
    refine sum_congr rfl fun r' hr' => sum_congr rfl fun t' _ => ?_
    by_cases h' : F r' t'
    · have h1 := h'.1
      congr 1
      rw [vl_new hi x (by omega), vl_new hi x' (by omega)]
      refine ub_dep _ _ _ _ _ _ _ fun u' hu' => hx u' ?_
      rw [← (mem_filter.1 hr').2]; exact dv_upto _ hu'
    · rw [ind_false h']; simp
  · -- mean
    change ∑ y, P.q s i u y * G u (update x u y) ≤ g u
    simp only [G, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun r' hr' => ?_
    rw [sum_comm]
    refine sum_le_sum fun t' _ => ?_
    by_cases h' : F r' t'
    · have h1 := h'.1
      rw [ind_true h', one_mul]
      simp only [one_mul]
      have h2 := I.vl_mean hi x (r := r') (by omega) h'.2.1
      rwa [(mem_filter.1 hr').2] at h2
    · simp [ind_false h']

/-- the left over neighbours -/
lemma E3_pr {nJ : ℕ} (C : P.a.Rare nJ) {r : R} (hr : i ≤ s.ρ r) {t : L} (ht : s.c r t ≠ 0) :
    (I.sys hi.le).Pr (fun x => P.OO s i r t + P.a.ε * (P.a.p * P.a.D) < P.ON s i x r t)
      ≤ Real.exp (C.τ₃ ^ 2 * (P.a.k * P.a.l) * (3 * (P.a.p * P.a.D))
        - C.τ₃ * (P.a.ε * (P.a.p * P.a.D))) := by
  have l0 := P.a.l0
  let F : R → L → Prop := fun r' t' => i ≤ s.ρ r' ∧ s.c r' t' ≠ 0 ∧ P.X r t r' t'
  let G : V → (V → R → L) → ℝ := fun u x => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * P.wo (P.step s i x) (i + 1) r'
  let g : V → ℝ := fun u => ∑ r' ∈ univ.filter (fun r' => P.β r' = u), ∑ t',
    ind (F r' t') * (if s.ρ r' = P.a.T then 1 else P.a.p)
  have hG : ∀ x, ∑ u, G u x = P.ON s i x r t := fun x => sum_fiberwise univ P.β _
  have hg : ∑ u, g u = P.OO s i r t := sum_fiberwise univ P.β _
  have wo1 : ∀ x r', P.wo (P.step s i x) (i + 1) r' ≤ 1 := fun x r' => by
    unfold wo; split_ifs <;> linarith [P.a.p1]
  have h := (I.sys hi.le).tail_seq P.rk P.inj ⟨fun _ => s.w⟩ (G := G)
    (s := P.a.k * P.a.l) (t := C.τ₃) (u := P.a.ε * (P.a.p * P.a.D)) (g := g)
    (fun u x => sum_nonneg fun r' _ => sum_nonneg fun t' _ =>
      mul_nonneg (ind_nonneg _) (wo0 _ _ _)) (fun u x => ?_) (fun u x x' hx => ?_)
    (fun u x => ?_) C.h3 C.s3
  · simp only [hG] at h
    rw [hg] at h
    refine h.trans (Real.exp_le_exp.2 (sub_le_sub_right ?_ _))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (I.O r t hr ht).trans ?_
    have := P.a.iε hi.le
    have e0 := P.a.p0
    have d0 := P.a.D1
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc G u x ≤ ∑ r' ∈ univ.filter (fun r' => P.β r' = u), P.a.l := by
          refine sum_le_sum fun r' _ => ?_
          by_cases h' : i ≤ s.ρ r'
          · refine le_trans (sum_le_sum fun t' _ => ?_) (I.deg r t r' hr ht h')
            refine (mul_le_of_le_one_right (ind_nonneg _) (wo1 x r')).trans ?_
            exact ind_mono fun h => h.2
          · refine le_trans (le_of_eq (sum_eq_zero fun t' _ => ?_)) l0
            rw [ind_false (fun h => h' h.1), zero_mul]
      _ = (P.Bl u).card * P.a.l := by rw [sum_const, nsmul_eq_mul]; rfl
      _ ≤ P.a.k * P.a.l := by
          have : ((P.Bl u).card : ℝ) ≤ P.a.k := by exact_mod_cast P.size u
          exact mul_le_mul_of_nonneg_right this l0
  · refine sum_congr rfl fun r' hr' => sum_congr rfl fun t' _ => ?_
    by_cases h' : F r' t'
    · congr 1
      rw [wo_new hi x r' h'.1, wo_new hi x' r' h'.1]
      have e : P.rej s i x (P.β r') ↔ P.rej s i x' (P.β r') := by
        refine rej_congr fun u' hu' => hx u' ?_
        rw [← (mem_filter.1 hr').2]; exact dv_upto _ hu'
      rw [ind_congr e]
    · rw [ind_false h']; simp
  · change ∑ y, P.q s i u y * G u (update x u y) ≤ g u
    simp only [G, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun r' hr' => ?_
    rw [sum_comm]
    refine sum_le_sum fun t' _ => ?_
    have hu := (mem_filter.1 hr').2
    by_cases h' : F r' t'
    · have h1 := h'.1
      simp only [ind_true h', one_mul]
      simp only [wo_new hi _ r' h1, hu]
      by_cases h2 : s.ρ r' = i
      · simp only [h2, ite_true, rej_update]
        rw [ite_eq_right hi.ne]
        exact I.rej_mean x u
      · simp only [h2, ite_false]
        rw [← sum_mul, I.q1 hi.le, one_mul]
        unfold wo; rw [ite_eq_left h1]
    · simp [ind_false h']

end Inv
end Proc
end
end Thick
