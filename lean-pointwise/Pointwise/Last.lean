import Pointwise.RoundStep

/-!
# The last step

If the degrees are small compared with the lengths of the lists, choose independent uniform labels
conditional on no conflict.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- the uniform law on a nonempty set -/
def unif (A : Finset α) (h : A.Nonempty) : Law α where
  w a := ind (a ∈ A) * (1 / #A)
  nonneg a := mul_nonneg (ind_nonneg _) (by positivity)
  total := by
    have h1 : ∑ a, ind (a ∈ A) = #A := by rw [sum_ind]; congr 2; ext; simp
    have h2 : (0 : ℝ) < #A := by exact_mod_cast h.card_pos
    rw [← sum_mul, h1, mul_one_div_cancel h2.ne']

/-- uniform labels from the lists -/
def choice [Nonempty α] (Λ : ι → Finset α) (r : ι) : Law α :=
  if h : (Λ r).Nonempty then unif (Λ r) h else Law.dirac (Classical.arbitrary α)

lemma choice_mem [Nonempty α] {Λ : ι → Finset α} {r : ι} {a : α} (ha : a ∈ Λ r) :
    (choice Λ r).E (fun b => ind (b = a)) = 1 / #(Λ r) := by
  rw [Law.E_ind_eq]; unfold choice
  rw [dite_eq_left ⟨a, ha⟩]
  change ind (a ∈ Λ r) * _ = _
  rw [ind_true ha, one_mul]

lemma choice_supp [Nonempty α] {Λ : ι → Finset α} {r : ι} {a : α} (hr : (Λ r).Nonempty)
    (h : (choice Λ r).w a ≠ 0) : a ∈ Λ r := by
  unfold choice at h
  rw [dite_eq_left hr] at h
  by_contra h1
  exact h (by change ind (a ∈ Λ r) * _ = _; rw [ind_false h1, zero_mul])

/-- both labels of the conflict `u` are chosen -/
def Bc (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (u : (ι × α) × (ι × α)) (ω : ι → α) : Prop :=
  conf G Λ u.1 u.2 ∧ ω u.1.1 = u.1.2 ∧ ω u.2.1 = u.2.2

/-- the rows of the conflict `u` -/
def vc (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (u : (ι × α) × (ι × α)) : Finset ι :=
  univ.filter fun r => conf G Λ u.1 u.2 ∧ (r = u.1.1 ∨ r = u.2.1)

lemma mem_vc {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {u : (ι × α) × (ι × α)} {r : ι} :
    r ∈ vc G Λ u ↔ conf G Λ u.1 u.2 ∧ (r = u.1.1 ∨ r = u.2.1) := by simp [vc]

theorem last [Nonempty α] {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {L U D s η : ℝ}
    (hrow : ∀ r a b, ¬ G.Adj (r, a) (r, b)) (H : Inv G L U D s Λ) (L2 : 2 ≤ L) (LU : L ≤ U)
    (D0 : 0 ≤ D) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 100) (small : U * D ≤ η * L ^ 2) :
    ∃ P, Sol G Λ (fun m => (Real.exp (8 * η) / L) ^ m) (4 * η) P := by
  set q := Real.exp (8 * η) with hq
  have L0 : 0 < L := by linarith
  have q1 : 1 ≤ q := Real.one_le_exp (by linarith)
  have q2 : q ^ 2 ≤ 2 := by
    rw [hq, ← Real.exp_natCast_mul]
    have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ((2 : ℕ) : ℝ) * (8 * η))
      (by push_cast; rw [abs_of_nonneg (by positivity)]; linarith))).2
    push_cast at h5 ⊢
    nlinarith
  have low : ∀ {r a}, a ∈ Λ r → L ≤ #(Λ r) := fun {r a} h =>
    (H.low r).resolve_left (ne_empty_of_mem h)
  have rate : ∀ {r a}, a ∈ Λ r → 1 / (#(Λ r) : ℝ) ≤ 1 / L := fun {r a} h =>
    one_div_le_one_div_of_le L0 (low h)
  have ne : ∀ {u v : ι × α}, conf G Λ u v → u.1 ≠ v.1 := fun {u v} h he => by
    obtain ⟨r, a⟩ := u
    obtain ⟨r', b⟩ := v
    change r = r' at he
    subst he
    exact hrow r a b h.2.2
  have DL : D ≤ η * L := by
    have h1 : L * D ≤ L * (η * L) := by
      calc _ ≤ U * D := mul_le_mul_of_nonneg_right LU D0
        _ ≤ _ := small.trans_eq (by ring)
    exact le_of_mul_le_mul_left h1 L0
  -- two chosen labels
  have pair : ∀ {ν : Law (ι → α)}, Dom (choice Λ) q ν → ∀ {u v : ι × α}, conf G Λ u v →
      ν.E (fun ω => ind (Bc G Λ (u, v) ω)) ≤ 2 * (1 / #(Λ u.1)) * (1 / #(Λ v.1)) := by
    intro ν hν u v hc
    have h1 := hν {u.1, v.1} (fun ω => ind (ω u.1 = u.2) * ind (ω v.1 = v.2))
      (fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (Dep.mul ((dep_single u.1 fun o => ind (o = u.2)).mono (by simp))
        ((dep_single v.1 fun o => ind (o = v.2)).mono (by simp)))
    rw [Law.E_indep (choice Λ) (A := {u.1}) (B := {v.1}) (by simpa using ne hc)
      (dep_single u.1 fun o => ind (o = u.2)) (dep_single v.1 fun o => ind (o = v.2)),
      Law.pi_E_single (choice Λ) u.1 fun o => ind (o = u.2),
      Law.pi_E_single (choice Λ) v.1 fun o => ind (o = v.2), card_pair (ne hc),
      choice_mem hc.1, choice_mem hc.2.1] at h1
    refine (ν.E_mono fun ω => ?_).trans (h1.trans ?_)
    · rw [← ind_and]; exact ind_mono fun h => h.2
    · rw [mul_assoc 2]; exact mul_le_mul_of_nonneg_right q2 (by positivity)
  have count : ∀ r, ∑ u, ind (r ∈ vc G Λ u) ≤ 2 * (U * D) := by
    intro r
    have h : ∀ u : (ι × α) × (ι × α), ind (r ∈ vc G Λ u)
        ≤ ind (r = u.1.1) * ind (conf G Λ u.1 u.2) + ind (r = u.2.1) * ind (conf G Λ u.1 u.2) :=
      fun u => by
        rw [← ind_and, ← ind_and]
        by_cases h : r ∈ vc G Λ u
        · rw [ind_true h]
          have h := mem_vc.1 h
          rcases h.2 with h' | h'
          · rw [ind_true (⟨h', h.1⟩ : r = u.1.1 ∧ conf G Λ u.1 u.2)]
            linarith [ind_nonneg (r = u.2.1 ∧ conf G Λ u.1 u.2)]
          · rw [ind_true (⟨h', h.1⟩ : r = u.2.1 ∧ conf G Λ u.1 u.2)]
            linarith [ind_nonneg (r = u.1.1 ∧ conf G Λ u.1 u.2)]
        · rw [ind_false h]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
    have e : ∀ f : ι × α → ℝ, ∑ u : ι × α, ind (r = u.1) * f u = ∑ a, f (r, a) := fun f => by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum]
      rw [← sum_ind_eq r fun r' => ∑ a, f (r', a)]
      exact sum_congr rfl fun r' _ => by rw [ind_congr (eq_comm (a := r) (b := r'))]
    have hr : ∑ a, deg G Λ (r, a) ≤ U * D :=
      (row_deg H.deg r).trans (mul_le_mul_of_nonneg_right (H.up r) D0)
    refine (sum_le_sum fun u _ => h u).trans ?_
    rw [sum_add_distrib, two_mul]
    refine add_le_add (le_trans (le_of_eq ?_) hr) (le_trans (le_of_eq ?_) hr)
    · rw [Fintype.sum_prod_type]
      simp only [← mul_sum]
      exact e fun u => ∑ v, ind (conf G Λ u v)
    · rw [Fintype.sum_prod_type_right]
      simp only [← mul_sum]
      refine (e fun u => ∑ v, ind (conf G Λ v u)).trans ?_
      exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => ind_congr conf_comm
  have x1 : 2 / L ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have loc : Loc (choice Λ) q (Bc G Λ) (vc G Λ) (fun _ => 2 / L ^ 2) := by
    refine ⟨fun u ω ω' h => and_congr_right fun hc => ?_, fun _ => by positivity,
      fun _ => by linarith, q1, fun r => ?_, fun ν hν u => ?_⟩
    · rw [h _ (mem_vc.2 ⟨hc, Or.inl rfl⟩), h _ (mem_vc.2 ⟨hc, Or.inr rfl⟩)]
    · have h : ∑ _u ∈ univ.filter (fun u => r ∈ vc G Λ u), 2 / L ^ 2 ≤ 4 * η := by
        rw [sum_const, nsmul_eq_mul, ← sum_ind]
        calc _ ≤ 2 * (U * D) * (2 / L ^ 2) :=
              mul_le_mul_of_nonneg_right (count r) (by positivity)
          _ ≤ 2 * (η * L ^ 2) * (2 / L ^ 2) := by gcongr
          _ = _ := by field_simp; ring
      refine (prod_le_of_sum _ (fun _ _ => by positivity) (fun _ _ => x1) h).trans_eq ?_
      rw [hq]; congr 1; ring
    · by_cases hc : conf G Λ u.1 u.2
      · refine (pair hν (u := u.1) (v := u.2) hc).trans ?_
        have := mul_le_mul (rate hc.1) (rate hc.2.1) (by positivity) (by positivity)
        calc _ = 2 * (1 / (#(Λ u.1.1) : ℝ) * (1 / #(Λ u.2.1))) := by ring
          _ ≤ 2 * (1 / L * (1 / L)) := by linarith
          _ = _ := by field_simp
      · have : ∀ ω, ind (Bc G Λ u ω) = 0 := fun ω => ind_false fun h => hc h.1
        simp only [this]
        rw [Law.E_const]; positivity
  refine ⟨cond (choice Λ) (Bc G Λ) univ, fun x hx r hr => ?_, fun x hx r r' hc => ?_,
    fun S z _ hz => ?_, fun r a ha => ?_⟩
  · exact choice_supp hr ((cond_supp (loc.pos univ) hx).1 r)
  · exact (cond_supp (loc.pos univ) hx).2 ((r, x r), (r', x r')) (mem_univ _) ⟨hc, rfl, rfl⟩
  · have h := loc.dom univ S (fun x => ∏ r ∈ S, ind (x r = z r))
      (fun _ => prod_nonneg fun _ _ => ind_nonneg _) (dep_prod S fun r b => ind (b = z r))
    rw [Law.pi_E_prod (choice Λ) S fun r b => ind (b = z r)] at h
    simp only [ind_all]
    refine h.trans ?_
    rw [div_pow, div_eq_mul_one_div, ← one_div_pow, ← prod_const (1 / L)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact prod_le_prod₀ (fun r _ => Law.E_nonneg _ fun _ => ind_nonneg _) fun r hr => by
      rw [choice_mem (hz r hr)]; exact rate (hz r hr)
  · obtain ⟨ρ, hρ, h⟩ := loc.lower univ (A := {r}) (f := fun ω => ind (ω r = a))
      (fun _ => ind_nonneg _) (dep_single _ fun o => ind (o = a))
    rw [Law.pi_E_single (choice Λ) r fun o => ind (o = a), choice_mem ha, Rd.sum_filter_ind] at h
    have c0 : (0 : ℝ) < #(Λ r) := L0.trans_le (low ha)
    have c1 : 0 ≤ 2 * (1 / (#(Λ r) : ℝ)) :=
      mul_nonneg zero_le_two (one_div_nonneg.2 c0.le)
    set b := 2 * (1 / (#(Λ r) : ℝ)) * (1 / L) with hb
    have b0 : 0 ≤ b := mul_nonneg c1 (one_div_nonneg.2 L0.le)
    have h1 : ∑ u, ind (¬ Disjoint (vc G Λ u) {r})
        * ρ.E (fun ω => ind (ω r = a) * ind (Bc G Λ u ω)) ≤ 4 * η / #(Λ r) := by
      have h2 : ∀ u : (ι × α) × (ι × α), ind (¬ Disjoint (vc G Λ u) {r})
          * ρ.E (fun ω => ind (ω r = a) * ind (Bc G Λ u ω))
          ≤ (ind (u.1 = (r, a)) * ind (conf G Λ u.1 u.2)
            + ind (u.2 = (r, a)) * ind (conf G Λ u.1 u.2)) * b := by
        rintro ⟨u, v⟩
        have n1 := ind_nonneg (u = (r, a))
        have n2 := ind_nonneg (v = (r, a))
        rw [disjoint_singleton_right, not_not]
        by_cases hi : r ∈ vc G Λ (u, v)
        · have hc : conf G Λ u v := (mem_vc.1 hi).1
          rw [ind_true hi, one_mul, ind_true hc, mul_one, mul_one]
          have h4 := (ρ.E_mono fun ω => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _) :
              ρ.E (fun ω => ind (ω r = a) * ind (Bc G Λ (u, v) ω))
              ≤ ρ.E (fun ω => ind (Bc G Λ (u, v) ω))).trans (pair hρ hc)
          rcases (mem_vc.1 hi).2 with hr | hr
          · change r = u.1 at hr
            by_cases hu : u = (r, a)
            · rw [ind_true hu]
              have h5 : 2 * (1 / (#(Λ u.1) : ℝ)) * (1 / #(Λ v.1)) ≤ b := by
                rw [hb, ← hr]
                exact mul_le_mul_of_nonneg_left (rate hc.2.1) c1
              nlinarith [mul_nonneg n2 b0]
            · have h5 : ∀ ω : ι → α, ind (ω r = a) * ind (Bc G Λ (u, v) ω) = 0 := fun ω => by
                rw [← ind_and]
                refine ind_false fun h6 => hu ?_
                have h7 : ω u.1 = u.2 := h6.2.2.1
                rw [← hr, h6.1] at h7
                exact Prod.ext hr.symm h7.symm
              rw [funext h5, Law.E_const]
              exact mul_nonneg (add_nonneg n1 n2) b0
          · change r = v.1 at hr
            by_cases hv : v = (r, a)
            · rw [ind_true hv]
              have h5 : 2 * (1 / (#(Λ u.1) : ℝ)) * (1 / #(Λ v.1)) ≤ b := by
                rw [hb, ← hr]
                have := mul_le_mul_of_nonneg_left (rate hc.1) c1
                linarith
              nlinarith [mul_nonneg n1 b0]
            · have h5 : ∀ ω : ι → α, ind (ω r = a) * ind (Bc G Λ (u, v) ω) = 0 := fun ω => by
                rw [← ind_and]
                refine ind_false fun h6 => hv ?_
                have h7 : ω v.1 = v.2 := h6.2.2.2
                rw [← hr, h6.1] at h7
                exact Prod.ext hr.symm h7.symm
              rw [funext h5, Law.E_const]
              exact mul_nonneg (add_nonneg n1 n2) b0
        · rw [ind_false hi, zero_mul]
          exact mul_nonneg (add_nonneg (mul_nonneg n1 (ind_nonneg _))
            (mul_nonneg n2 (ind_nonneg _))) b0
      refine (sum_le_sum fun u _ => h2 u).trans ?_
      rw [← sum_mul, sum_add_distrib]
      have h3 : ∑ u : (ι × α) × (ι × α), ind (u.1 = (r, a)) * ind (conf G Λ u.1 u.2) ≤ D := by
        refine le_trans (le_of_eq ?_) (H.deg (r, a))
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum]
        exact sum_ind_eq (r, a) fun u => ∑ v, ind (conf G Λ u v)
      have h4 : ∑ u : (ι × α) × (ι × α), ind (u.2 = (r, a)) * ind (conf G Λ u.1 u.2) ≤ D := by
        refine le_trans (le_of_eq ?_) (H.deg (r, a))
        rw [Fintype.sum_prod_type_right]
        simp only [← mul_sum]
        refine (sum_ind_eq (r, a) fun u => ∑ v, ind (conf G Λ v u)).trans ?_
        exact sum_congr rfl fun v _ => ind_congr conf_comm
      calc _ ≤ (D + D) * b := mul_le_mul_of_nonneg_right (add_le_add h3 h4) b0
        _ ≤ (η * L + η * L) * b := mul_le_mul_of_nonneg_right (by linarith) b0
        _ = _ := by rw [hb]; field_simp; ring
    refine le_trans (le_of_eq ?_) ((sub_le_sub_left h1 _).trans h)
    ring

end
end Pointwise
