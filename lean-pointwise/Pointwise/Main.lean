import Pointwise.Statement
import Pointwise.Tilted

/-!
# Exactly uniform rows and the final theorem

The laws that satisfy (3) for two or more rows form a compact convex set. If the uniform rows were
not among their rows, a linear functional would separate them. `tilted` gives a law on the wrong
side of it.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- laws on the legal words with (3) for two or more rows -/
def lawSet (G : SimpleGraph (ι × α)) (d : ℕ) : Set ((ι → α) → ℝ) :=
  {P | (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
    (∀ x, (¬ ∀ r r', ¬ G.Adj (r, x r) (r', x r')) → P x = 0) ∧
    ∀ (S : Finset ι) (z : ι → α), 2 ≤ #S →
      ∑ x, P x * ind (∀ r ∈ S, x r = z r) ≤ √2 ^ (#S - 1) / (2 * (d : ℝ)) ^ #S}

/-- the probabilities of single labels -/
def rowMap : ((ι → α) → ℝ) →ₗ[ℝ] (ι × α → ℝ) where
  toFun P v := ∑ x, P x * ind (x v.1 = v.2)
  map_add' P Q := by
    funext v
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c P := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply]

lemma lawSet_convex (G : SimpleGraph (ι × α)) (d : ℕ) : Convex ℝ (lawSet G d) := by
  rintro P ⟨p1, p2, p3, p4⟩ Q ⟨q1, q2, q3, q4⟩ a b ha hb hab
  refine ⟨fun x => ?_, ?_, fun x hx => ?_, fun S z hS => ?_⟩
  · exact add_nonneg (mul_nonneg ha (p1 x)) (mul_nonneg hb (q1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, p2, q2]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p3 x hx, q3 x hx, mul_zero, add_zero]
  · have h1 := mul_le_mul_of_nonneg_left (p4 S z hS) ha
    have h2 := mul_le_mul_of_nonneg_left (q4 S z hS) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum]
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← add_mul, hab, one_mul]

lemma lawSet_compact (G : SimpleGraph (ι × α)) (d : ℕ) : IsCompact (lawSet G d) := by
  refine (isCompact_Icc (a := (0 : (ι → α) → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {P : (ι → α) → ℝ | ∀ x, 0 ≤ P x} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {P : (ι → α) → ℝ | ∑ x, P x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    have h3 : IsClosed {P : (ι → α) → ℝ |
        ∀ x, (¬ ∀ r r', ¬ G.Adj (r, x r) (r', x r')) → P x = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply x) continuous_const
    have h4 : IsClosed {P : (ι → α) → ℝ | ∀ (S : Finset ι) (z : ι → α), 2 ≤ #S →
        ∑ x, P x * ind (∀ r ∈ S, x r = z r) ≤ √2 ^ (#S - 1) / (2 * (d : ℝ)) ^ #S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum _ fun x _ =>
          (continuous_apply x).mul continuous_const) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  · rintro P ⟨p1, p2, -, -⟩
    refine ⟨p1, fun x => ?_⟩
    rw [Pi.one_apply, ← p2]
    exact single_le_sum (fun x _ => p1 x) (mem_univ x)

lemma Law.mem_lawSet {G : SimpleGraph (ι × α)} {d : ℕ} (P : Law (ι → α))
    (h1 : ∀ x, P.w x ≠ 0 → ∀ r r', ¬ G.Adj (r, x r) (r', x r'))
    (h2 : ∀ (S : Finset ι) (z : ι → α), 2 ≤ #S → P.E (fun x => ind (∀ r ∈ S, x r = z r))
      ≤ √2 ^ (#S - 1) / (2 * (d : ℝ)) ^ #S) : P.w ∈ lawSet G d :=
  ⟨P.nonneg, P.total, fun x hx => by by_contra h; exact hx (h1 x h), h2⟩

/-- **Separation.** If all tilted rows occur approximately, the uniform rows occur exactly. -/
theorem uniform_rows {G : SimpleGraph (ι × α)} {d : ℕ} (d0 : 0 < d)
    (hα : Fintype.card α = 2 * d)
    (H : ∀ h : ι × α → ℝ, (∀ v, |h v| ≤ 2) → (∀ r, ∑ a, h (r, a) = 0) → ∃ P ∈ lawSet G d,
      ∀ v, |rowMap P v - (1 + gam * h v) / (2 * d)| ≤ gam / 4 / (2 * d)) :
    ∃ P ∈ lawSet G d, ∀ v, rowMap P v = 1 / (2 * d) := by
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have g0 : (0 : ℝ) < gam := by unfold gam; norm_num
  have cα : (∑ _a : α, (1 : ℝ)) = 2 * d := by simp [hα]
  by_contra hno
  have hnot : (fun _ => 1 / (2 * d) : ι × α → ℝ) ∉ rowMap '' lawSet G d := by
    rintro ⟨P, hP, h⟩
    exact hno ⟨P, hP, fun v => congrFun h v⟩
  have hc : Continuous (rowMap : ((ι → α) → ℝ) →ₗ[ℝ] (ι × α → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_closed_point
    ((lawSet_convex G d).linear_image rowMap) ((lawSet_compact G d).image hc).isClosed hnot
  -- the functional in coordinates
  let w : ι × α → ℝ := fun v => f (Pi.single v 1)
  have hw : ∀ y : ι × α → ℝ, f y = ∑ v, w v * y v := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun v _ => ?_
    have : (Pi.single v (y v) : ι × α → ℝ) = y v • Pi.single v 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  -- subtract the mean of each row
  let w' : ι × α → ℝ := fun v => w v - (∑ b, w (v.1, b)) / (2 * d)
  have w'0 : ∀ r, ∑ a, w' (r, a) = 0 := fun r => by
    simp only [w']
    rw [sum_sub_distrib, ← mul_one ((∑ b, w (r, b)) / (2 * (d : ℝ))), ← mul_sum, cα]
    field_simp; ring
  let g : ι × α → ℝ := fun v => SignType.sign (w' v)
  have g1 : ∀ v, |g v| ≤ 1 := fun v => by
    simp only [g]
    rcases lt_trichotomy (w' v) 0 with h | h | h
    · rw [sign_neg h]; norm_num
    · rw [h, sign_zero]; norm_num
    · rw [sign_pos h]; norm_num
  let h : ι × α → ℝ := fun v => g v - (∑ b, g (v.1, b)) / (2 * d)
  have h2 : ∀ v, |h v| ≤ 2 := fun v => by
    have k1 : |∑ b, g (v.1, b)| ≤ 2 * d :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => g1 _).trans_eq cα)
    have k2 : |(∑ b, g (v.1, b)) / (2 * (d : ℝ))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * d), div_le_one (by positivity)]
      exact k1
    calc _ ≤ |g v| + |(∑ b, g (v.1, b)) / (2 * (d : ℝ))| := abs_sub _ _
      _ ≤ 2 := by linarith [g1 v]
  have h0 : ∀ r, ∑ a, h (r, a) = 0 := fun r => by
    simp only [h]
    rw [sum_sub_distrib, ← mul_one ((∑ b, g (r, b)) / (2 * (d : ℝ))), ← mul_sum, cα]
    field_simp; ring
  obtain ⟨P, hP, hP1⟩ := H h h2 h0
  have hlt : f (rowMap P) < f fun _ => 1 / (2 * d) := (hf1 _ ⟨P, hP, rfl⟩).trans hf2
  rw [hw, hw] at hlt
  -- both sides change equally
  have rows : ∀ r, ∑ a, rowMap P (r, a) = 1 := fun r => by
    change ∑ a, ∑ x, P x * ind (x r = a) = 1
    rw [sum_comm, ← hP.2.1]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    have := sum_ind_eq (x r) fun _ : α => (1 : ℝ)
    simp only [mul_one] at this
    have e : ∑ a, ind (x r = a) = 1 := by
      rw [← this]; exact sum_congr rfl fun a _ => ind_congr eq_comm
    rw [e, mul_one]
  have shift : ∀ y : ι × α → ℝ, (∀ r, ∑ a, y (r, a) = 1) →
      ∑ v, w' v * y v = ∑ v, w v * y v - ∑ r, (∑ b, w (r, b)) / (2 * d) := fun y hy => by
    simp only [w', sub_mul]
    rw [sum_sub_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    simp only
    rw [← mul_sum, hy, mul_one]
  have s1 := shift _ rows
  have s2 := shift (fun _ => 1 / (2 * d)) fun r => by
    rw [← mul_one (1 / (2 * (d : ℝ))), ← mul_sum, cα]; field_simp
  have e2 : ∑ v, w' v * (1 / (2 * (d : ℝ))) = 0 := by
    rw [← sum_mul, Fintype.sum_prod_type]
    simp only [w'0]; simp
  rw [e2] at s2
  have neg : ∑ v, w' v * rowMap P v < 0 := by linarith
  -- the tilt wins
  have sw : ∀ v, w' v * g v = |w' v| := fun v => by
    simp only [g]; rw [mul_comm]; exact sign_mul_self (w' v)
  have wh : ∑ v, w' v * h v = ∑ v, |w' v| := by
    have : ∀ v, w' v * h v = |w' v| - w' v * ((∑ b, g (v.1, b)) / (2 * d)) := fun v => by
      rw [← sw v]; simp only [h]; ring
    simp only [this]
    rw [sum_sub_distrib]
    have : ∑ v : ι × α, w' v * ((∑ b, g (v.1, b)) / (2 * (d : ℝ))) = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun r _ => ?_
      simp only
      rw [← sum_mul, w'0, zero_mul]
    rw [this, sub_zero]
  have lower : ∀ v, w' v * ((1 + gam * h v) / (2 * d)) - |w' v| * (gam / 4 / (2 * d))
      ≤ w' v * rowMap P v := fun v => by
    have k1 : |w' v * (rowMap P v - (1 + gam * h v) / (2 * d))|
        ≤ |w' v| * (gam / 4 / (2 * d)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP1 v) (abs_nonneg _)
    have k2 := (abs_le.1 k1).1
    linarith
  have total := sum_le_sum fun v (_ : v ∈ univ) => lower v
  rw [sum_sub_distrib, ← sum_mul] at total
  have e3 : ∑ v, w' v * ((1 + gam * h v) / (2 * (d : ℝ))) = gam / (2 * d) * ∑ v, |w' v| := by
    rw [← wh, mul_sum]
    have : ∀ v, w' v * ((1 + gam * h v) / (2 * (d : ℝ)))
        = w' v * (1 / (2 * d)) + gam / (2 * d) * (w' v * h v) := fun v => by ring
    simp only [this]
    rw [sum_add_distrib, e2, zero_add]
  rw [e3] at total
  have nn : 0 ≤ ∑ v, |w' v| := sum_nonneg fun _ _ => abs_nonneg _
  have k3 : 0 ≤ (∑ v, |w' v|) * (gam / (2 * d) * (3 / 4)) := by positivity
  have k4 : gam / 4 / (2 * (d : ℝ)) = gam / (2 * d) / 4 := by ring
  rw [k4] at total
  linarith

/-- Theorem 2.1 for rows of `2 d` labels of any names. -/
theorem flat_law : ∃ δ : ℝ, 0 < δ ∧ ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (G : SimpleGraph (ι × α)) (d : ℕ), 0 < d → Fintype.card α = 2 * d →
    (∀ r a b, ¬ G.Adj (r, a) (r, b)) → (∀ u, deg G (fun _ => univ) u ≤ d) →
    (∀ u r, ldeg G (fun _ => univ) u r ≤ δ * d) → ∃ P : Law (ι → α),
      (∀ x, P.w x ≠ 0 → ∀ r r', ¬ G.Adj (r, x r) (r', x r')) ∧
      ∀ (S : Finset ι) (z : ι → α), S.Nonempty → P.E (fun x => ind (∀ r ∈ S, x r = z r))
        ≤ √2 ^ (#S - 1) / (2 * (d : ℝ)) ^ #S := by
  obtain ⟨M₀, M8, h⟩ := tilted
  have M0 : 0 < M₀ := by linarith
  refine ⟨1 / (2 * M₀), by positivity, ?_⟩
  intro ι α _ _ _ G d d0 hα hrow hdeg hloc
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  by_cases hd : (d : ℝ) < 2 * M₀
  · -- no conflicts
    have none : ∀ u v, ¬ G.Adj u v := fun u v hadj => by
      have h1 := hloc u v.1
      have h2 : 1 ≤ ldeg G (fun _ => univ) u v.1 := by
        have h3 := single_le_sum (f := fun b => ind (conf G (fun _ => univ) u (v.1, b)))
          (fun _ _ => ind_nonneg _) (mem_univ v.2)
        beta_reduce at h3
        rwa [ind_true (show conf G (fun _ => univ) u (v.1, v.2) from ⟨mem_univ _, mem_univ _, hadj⟩)] at h3
      have h4 : 1 / (2 * M₀) * d < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]; exact hd
      linarith
    have cu : (#(univ : Finset α) : ℝ) = 2 * d := by rw [card_univ, hα]; push_cast; ring
    have hinv : Inv G (2 * d) (2 * d) 0 0 fun _ : ι => (univ : Finset α) := by
      refine ⟨fun r => Or.inr cu.ge, fun r => cu.le, fun u => ?_, fun u r => ?_⟩
      · exact (sum_eq_zero fun v _ => ind_false fun hc => none _ _ hc.2.2).le
      · exact (sum_eq_zero fun v _ => ind_false fun hc => none _ _ hc.2.2).le
    obtain ⟨P, hP⟩ := last (η := 0) hrow hinv (by linarith) le_rfl le_rfl le_rfl (by norm_num)
      (by simp)
    refine ⟨P, fun x _ r r' => none _ _, fun S z hS => ?_⟩
    refine (hP.up S z hS fun _ _ => mem_univ _).trans ?_
    rw [mul_zero, Real.exp_zero, div_pow, one_pow]
    refine div_le_div_of_nonneg_right (one_le_pow₀ ?_) (by positivity)
    exact Real.one_le_sqrt.2 one_le_two
  · -- the scale `M`
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := (d : ℝ) / M₀) (y := 2)
      (by rw [le_div_iff₀ M0]; linarith) one_lt_two
    have k0 : k ≠ 0 := fun h0 => by
      rw [h0, zero_add, pow_one, div_lt_iff₀ M0] at hk2
      exact hd hk2
    obtain ⟨J, rfl⟩ : ∃ J, k = J + 1 := ⟨k - 1, by omega⟩
    have P0 : (0 : ℝ) < 2 ^ (J + 1) := by positivity
    rw [le_div_iff₀ M0] at hk1
    rw [div_lt_iff₀ M0, pow_succ] at hk2
    obtain ⟨Pw, hPw, hrows⟩ := uniform_rows (G := G) d0 hα fun g g2 g0 => by
      obtain ⟨P, p1, p2, p3⟩ := h G hrow d J (d / 2 ^ (J + 1))
        (by rw [le_div_iff₀ P0]; linarith) (by rw [div_lt_iff₀ P0]; linarith) (by field_simp) hα
        hdeg hloc g g2 g0
      exact ⟨P.w, P.mem_lawSet p1 p2, fun v => p3 v.1 v.2⟩
    obtain ⟨q1, q2, q3, q4⟩ := hPw
    refine ⟨⟨Pw, q1, q2⟩, fun x hx => ?_, fun S z hS => ?_⟩
    · by_contra hc; exact hx (q3 x hc)
    · rcases (Nat.succ_le_of_lt hS.card_pos).eq_or_lt with h1 | h1
      · obtain ⟨r, rfl⟩ := card_eq_one.1 h1.symm
        refine le_of_eq ?_
        have := hrows (r, z r)
        simp only [card_singleton, mem_singleton, forall_eq, Nat.sub_self, pow_zero, pow_one]
        exact this
      · exact q4 S z h1

/-- **Theorem 1.1 A and Theorem 2.1 of the paper**, in the form of `Statement.lean`. -/
theorem thinLinks : ThinLinks := by
  obtain ⟨δ, δ0, h⟩ := flat_law
  refine ⟨δ, δ0, fun n d hd G hG => ?_⟩
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨P, h1, h2⟩ := h G d hd (by simp) hG.rows (fun u => by
      rw [deg_card]
      refine (Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (hG.degree u)))
      exact (G.mem_neighborFinset u v).2 (mem_filter.1 hv).2.2.2) (fun u r => by
      refine le_trans (le_of_eq ?_) (hG.localDegree u r)
      unfold Pointwise.ldeg
      rw [sum_ind]
      congr 2; ext a; simp [conf])
  have hm : ∀ (S : Finset (Fin n)) z, marginal P.w S z
      = P.E fun x => ind (∀ r ∈ S, x r = z r) := fun S z => by
    unfold marginal Law.E ind
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    by_cases hx : ∀ r ∈ S, x r = z r
    · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  refine ⟨P.w, ⟨P.nonneg, P.total, h1⟩, fun S hS z => ?_, fun S hS z => ?_⟩ <;>
    obtain ⟨m, hSm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩ <;>
    rw [hm] <;> refine (h2 S z hS).trans ?_ <;> rw [hSm, Nat.add_sub_cancel]
  · have h3 : √2 ^ m ≤ 2 ^ m := by
      refine pow_le_pow_left₀ (Real.sqrt_nonneg 2) ?_ m
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ 2 ^ m * (2 * (d : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [pow_succ (2 : ℝ)]; ring
  · refine le_of_eq ?_
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring

end
end Pointwise
