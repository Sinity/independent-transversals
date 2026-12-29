import Weight.FreeScalarUnit

/-! # Rational comparison for a dominant bucket

The two signs correspond to the branches of the positive part in the
slope correction. Recover the denominators without ever dividing by v.
-/

noncomputable section
namespace Weight.FreeScalar
open Box

def pade (s : ℝ) := pn s / pd s
def dropRate (c v : ℝ) := pu c v / pd (c*v)

theorem pd_pos {s : ℝ} (hs : 0 ≤ s) : 0 < pd s := by
  change 0 < 60+24*s+3*s*s
  positivity

theorem pn_pos {s : ℝ} (hs : s ≤ 21/10) : 0 < pn s := by
  change 0 < 60-36*s+9*s*s-s*s*s
  linarith only [sq_nonneg (s-3), mul_le_mul_of_nonneg_right hs (sq_nonneg s), sq_nonneg s]

theorem pade_pos {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 21/10) : 0 < pade s :=
  div_pos (pn_pos hs') (pd_pos hs)

theorem dropRate_eq {v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) :
    1-pade (c*v) = v*dropRate c v := by
  have hd := pd_pos (mul_nonneg hc hv)
  unfold pade dropRate
  field_simp
  change 60+24*(c*v)+3*(c*v)*(c*v) -
    (60-36*(c*v)+9*(c*v)*(c*v)-(c*v)*(c*v)*(c*v)) =
    v*(c*(60-6*(c*v)+(c*v)*(c*v)))
  ring

def slope (B x : ℝ) := 95/100*B/(8*(lo+x))
def penalty (B x : ℝ) := 2*(137/100)*max 0 (slope B x-4/10)

private theorem compensate {B x D W dx Z : ℝ} (hd : 0 < dx) (hx : 0 ≤ x)
    (hz : Z = (lo+x)*dx) (h0 : 0 ≤ W)
    (h1 : 0 ≤ (W+1096/1000*D)*8*Z - 2603/1000*B*dx*D) :
    penalty B x * D ≤ W := by
  unfold penalty
  rcases le_total (slope B x-4/10) 0 with h | h
  · simpa [max_eq_left h]
  rw [max_eq_right h, slope]
  have := lo_pos
  rw [hz] at h1
  field_simp
  apply le_of_mul_le_mul_right _ hd
  unfold lo at h1
  linarith only [h1]

private theorem clear_primary {L M N d₁ d₂ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (J n₁ n₂ u₁ u₂ k B q v b : ℝ) :
    let dx := L*M*d₂
    let x := 2*(99/100)*J*n₂
    let A := lo*N+2*(lo+b)
    let Z := lo*dx+x
    let T := (Z+4*k*v*v*x)*d₁+2*lo*n₁*M*d₂
    let H := hi*M*d₂*u₁*N + J*u₂*d₁*N - 99/100*(lo+2*b)*L*d₂*d₁ - 2*k*v*x*d₁*N
    let D := A*T
    let W := (q*(2-v-k*v)-26/1000)*D-B*H
    let j := J/(L*M)
    let X := 2*(99/100)*j*(n₂/d₂)
    let Y := lo+2*(lo/L)*(n₁/d₁)+X
    let loss := hi/L*(u₁/d₁) + j*(u₂/d₂) - 99/100*(lo+2*b)/(N*M)
    0 ≤ X → 0 ≤ W → 0 ≤ (W+1096/1000*D)*8*Z - 2603/1000*B*dx*D →
      B*(loss-2*k*v*X) ≤ (q*(2-v-k*v)-26/1000-penalty B X) *
        ((lo+2*((lo+b)/N))*(Y+4*(k*v^2)*X)) := by
  intro dx x A Z T H D W j X Y loss hx h0 h1
  have hd : 0 < dx := by unfold dx; positivity
  have hx' : X*dx = x := by unfold X dx j x; field_simp
  have hz : Z = (lo+X)*dx := by rw [add_mul, hx']
  have hw := compensate hd hx hz h0 h1
  have hD : ((lo+2*((lo+b)/N))*(Y+4*(k*v^2)*X))*(dx*d₁*N) = D := by
    have hA : (lo+2*((lo+b)/N))*N = A := by unfold A; field_simp
    have hT : (Y+4*(k*v^2)*X)*(dx*d₁) = T := by
      have hh : (lo/L)*(n₁/d₁)*(dx*d₁) = lo*n₁*M*d₂ := by unfold dx; field_simp
      unfold T
      rw [hz, ← hx']
      unfold Y
      linarith only [hh]
    rw [show D = A*T by rfl, ← hA, ← hT]
    ring
  have hH : (loss-2*k*v*X)*(dx*d₁*N) = H := by
    unfold H
    rw [← hx']
    unfold loss j dx
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < dx*d₁*N by positivity)
  rw [mul_assoc, hH, mul_assoc (q*_ - _ - _), hD]
  change penalty B X * D ≤ (q*(2-v-k*v)-26/1000)*D-B*H at hw
  linarith only [hw]

def L (v : ℝ) := lo+(1-v)
def M (v b : ℝ) := L v+(1+v)*b
def N (b : ℝ) := lo+1+b
def j (v b : ℝ) := (1-v*v)*b/(L v*M v b)
def xLow (v b : ℝ) := 2*(99/100)*j v b*pade (4603/1000*v)
def yLow (v b : ℝ) := lo+2*(lo/L v)*pade (136/100*v)+xLow v b
def loss (v b : ℝ) := hi/L v*dropRate (136/100) v + j v b*dropRate (4603/1000) v -
  99/100*(lo+2*b)/(N b*M v b)

variable {v b k a p X B q : ℝ}

theorem L_pos (hv' : v ≤ 45/100) : 0 < L v := by
  unfold L lo
  linarith

theorem M_pos (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b) : 0 < M v b :=
  add_pos_of_pos_of_nonneg (L_pos hv') (by positivity)

theorem N_pos (hb : 0 ≤ b) : 0 < N b := by unfold N lo; positivity

theorem j_nonneg (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b) : 0 ≤ j v b := by
  exact div_nonneg (mul_nonneg (by nlinarith) hb) (mul_pos (L_pos hv') (M_pos hv hv' hb)).le

theorem x_nonneg (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b) : 0 ≤ xLow v b :=
  mul_nonneg (mul_nonneg (by norm_num) (j_nonneg hv hv' hb))
    (pade_pos (by positivity) (by linarith)).le

theorem y_pos (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b) : 0 < yLow v b := by
  have := lo_pos
  have := L_pos hv'
  have := x_nonneg hv hv' hb
  have : 0 < pade (136/100*v) := pade_pos (by positivity) (by linarith)
  unfold yLow
  positivity

theorem primary_bound (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b)
    (hp : Primary k B q v b) :
    B*(loss v b-2*k*v*xLow v b) ≤ (q*(2-v-k*v)-26/1000-penalty B (xLow v b)) *
      ((lo+2*((lo+b)/N b))*(yLow v b+4*(k*v^2)*xLow v b)) :=
  clear_primary (L_pos hv') (M_pos hv hv' hb) (N_pos hb)
    (pd_pos (s := 136/100*v) (by positivity)) (pd_pos (s := 4603/1000*v) (by positivity))
    ((1-v*v)*b) (pn (136/100*v)) (pn (4603/1000*v)) (pu (136/100) v)
    (pu (4603/1000) v) k B q v b (x_nonneg hv hv' hb) (hp false) (hp true)

theorem primary_cases (h : Budget a p q X) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 21/1000 ≤ b) (hbp : b ≤ p) :
    ∃ B, hi+2*a ≤ B ∧ B ≤ 10924/10000 ∧ Primary 0 B q v b ∧ Primary 1 B q v b := by
  rcases h with ⟨ha,hp,rfl,_⟩ | ⟨ha,hp,rfl,_⟩
  · have hb' : b ≤ (↑(550 : ℕ) : ℝ)/1000 := by norm_num; linarith
    have h₀ := of_primary early0 hv hv' hb hb'
    have h₁ := of_primary early1 hv hv' hb hb'
    norm_num at h₀ h₁
    refine ⟨10924/10000, by unfold hi; linarith, le_rfl, ?_, ?_⟩ <;> norm_num <;> assumption
  · have hb' : b ≤ (↑(377 : ℕ) : ℝ)/1000 := by norm_num; linarith
    have h₀ := of_primary late0 hv hv' hb hb'
    have h₁ := of_primary late1 hv hv' hb hb'
    norm_num at h₀ h₁
    refine ⟨9684/10000, by unfold hi; linarith, by norm_num, ?_, ?_⟩ <;> norm_num <;> assumption

theorem room_nonneg {x : ℝ} (hx : 0 ≤ x) (hB : B ≤ 10924/10000) (hq : 54/100 ≤ q)
    (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hk : k ≤ 1) :
    0 ≤ q*(2-v-k*v)-26/1000-penalty B x := by
  have hs : slope B x ≤ 6/10 := by
    have := lo_pos
    rw [slope, div_le_iff₀ (by positivity)]
    unfold lo
    linarith
  have hc : 11/10 ≤ 2-v-k*v := by linarith [mul_le_mul_of_nonneg_right hk hv]
  have hw : 54/100*(11/10) ≤ q*(2-v-k*v) := by gcongr
  have hh : max 0 (slope B x-4/10) ≤ 2/10 := max_le (by norm_num) (by linarith)
  unfold penalty
  linarith only [hw, hh]

end Weight.FreeScalar
