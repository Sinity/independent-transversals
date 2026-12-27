import Excess
noncomputable section
namespace Six
open Finset
variable {R : Type*} [Fintype R] [DecidableEq R]
variable {Z x : R → ℝ} {e : R → R → ℝ} {δ : ℝ}

namespace Counts
variable (h : Counts Z x e δ)
include h

lemma floor {o r i j : R} {t C : ℝ} (hij : i ≠ j) (hi : i ≠ r) (hj : j ≠ r)
    (ht : 0 ≤ t) (hx : x o ≤ δ+t) (hy : ∀ k, k ≠ o → t ≤ δ-x k)
    (hc : 0 ≤ C) (hm : ∀ k, k ≠ r → (ρ x e δ r k)^2 ≤ C) :
    5+t+((ρ x e δ i j)^2-C)-(if r = o then 4*t else 0) ≤ Z r := by
  have hh := h.singleBound hij hi hj hc hm
  have hg := h.credit hij hi hj
  by_cases hr : r = o
  · subst r
    rw [ite_eq_left rfl]
    rcases le_total 0 (δ-x o) with ha|ha
    · rw [max_eq_right ha] at hg; linarith
    · rw [max_eq_left ha] at hg; linarith
  · rw [ite_eq_right hr]
    rw [max_eq_right (ht.trans (hy r hr))] at hg
    linarith [hy r hr]

/-- Select the largest excess and the largest one disjoint from it. Positive
excesses form a matching, so these two values control every deletion. -/
lemma lowData {o : R} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : t ≤ δ)
    (hx : x o ≤ δ+t) (hx' : 0 < t → x o = δ+t)
    (hy : ∀ k, k ≠ o → t ≤ δ-x k) :
    ∃ (P : Finset R) (i j k l : R), i ≠ j ∧ k ≠ l ∧ P.card ≤ 2 ∧
      0 ≤ (ρ x e δ i j)^2-(ρ x e δ k l)^2 ∧ (ρ x e δ i j)^2-(ρ x e δ k l)^2 ≤ 1 ∧
      (o ∈ P → (ρ x e δ i j)^2-(ρ x e δ k l)^2 ≤ (1-t)^2) ∧
      ∀ r ∈ univ, 5+t+(if r ∈ P then -((ρ x e δ i j)^2-(ρ x e δ k l)^2) else
        ((ρ x e δ i j)^2-(ρ x e δ k l)^2))-(if r = o then 4*t else 0) ≤ Z r := by
  obtain ⟨i,_,j,_,hij,hmax⟩ := best (univ : Finset R) (by rw [card_univ,h.six]; decide) (ρ x e δ)
  let P : Finset R := {i,j}
  have hp : P.card = 2 := by simp [P,hij]
  have hu : (univ : Finset R).card = 6 := by rw [card_univ,h.six]
  let V := univ \ P
  have hv : V.card = 4 := by
    unfold V; rw [card_sdiff_of_subset (subset_univ P),hu,hp]
  obtain ⟨k,hk,l,hl,hkl,hbest⟩ := best V (by omega) (ρ x e δ)
  let a := ρ x e δ i j
  let b := ρ x e δ k l
  have hb : 0 ≤ b := le_max_left _ _
  have hab : b ≤ a := hmax k (mem_univ _) l (mem_univ _) hkl
  have ha := hb.trans hab
  have ha' : a ≤ 1 := h.r1 hij
  have all (r s : R) (hne : r ≠ s) : ρ x e δ r s ≤ a :=
    hmax r (mem_univ _) s (mem_univ _) hne
  have off (r : R) (hr : r ∉ P) (s : R) (hs : s ≠ r) : ρ x e δ r s ≤ b := by
    by_cases hpos : 0 < a
    · by_cases hs' : s ∈ P
      · have hr' : r ≠ i ∧ r ≠ j := by simpa [P] using hr
        rw [h.rs r s]
        simp only [P,mem_insert,mem_singleton] at hs'
        rcases hs' with hs₁|hs₂
        · rw [hs₁,h.matching hij hr'.1.symm hr'.2.symm hpos]; exact hb
        · have hh : 0 < ρ x e δ j i := by rw [h.rs]; exact hpos
          rw [hs₂,h.matching hij.symm hr'.2.symm hr'.1.symm hh]; exact hb
      exact hbest r (mem_sdiff.mpr ⟨mem_univ _,hr⟩) s (mem_sdiff.mpr ⟨mem_univ _,hs'⟩) hs.symm
    exact (all r s hs.symm).trans ((le_of_not_gt hpos).trans hb)
  refine ⟨P,i,j,k,l,hij,hkl,hp.le,sub_nonneg.mpr (pow_le_pow_left₀ hb hab 2),
    by change a^2-b^2 ≤ 1; nlinarith [sq_nonneg b],?_,?_⟩
  · intro ho
    have hm : a ≤ 1-t := by
      rcases ht.eq_or_lt with he|hg
      · rw [← he,sub_zero]; exact ha'
      simp only [P,mem_insert,mem_singleton] at ho
      rcases ho with ho|ho
      · subst o; exact h.firstCap hij.symm (by linarith) (hx' hg)
      · subst o; unfold a; rw [h.rs]; exact h.firstCap hij (by linarith) (hx' hg)
    nlinarith [sq_nonneg b]
  · intro r _
    by_cases hr : r ∈ P
    · have hkr : k ≠ r := fun eq ↦ (mem_sdiff.mp hk).2 (eq.symm ▸ hr)
      have hlr : l ≠ r := fun eq ↦ (mem_sdiff.mp hl).2 (eq.symm ▸ hr)
      rw [ite_eq_left hr,neg_sub]
      exact h.floor hkl hkr hlr ht hx hy (sq_nonneg a)
        (fun s hs ↦ pow_le_pow_left₀ (le_max_left _ _) (all r s hs.symm) 2)
    · rw [ite_eq_right hr]
      have hr' : r ≠ i ∧ r ≠ j := by simpa [P] using hr
      exact h.floor hij hr'.1.symm hr'.2.symm ht hx hy (sq_nonneg b)
        (fun s hs ↦ pow_le_pow_left₀ (le_max_left _ _) (off r hr s hs) 2)

/-- The bound for five deletions, and the only case in which it is attained. -/
lemma lowSum {o i j k l : R} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : t ≤ δ)
    (hx' : 0 < t → x o = δ+t) (hij : i ≠ j)
    (ha : (ρ x e δ i j)^2-(ρ x e δ k l)^2 ≤ 1) (r : R) :
    30+2*((ρ x e δ i j)^2-(ρ x e δ k l)^2)+5*t ≤ ∑ s ∈ univ.erase r, Z s ∧
    (∑ s ∈ univ.erase r, Z s = 30+2*((ρ x e δ i j)^2-(ρ x e δ k l)^2)+5*t → δ = 0) := by
  have hX : X x ≤ 4*δ := by
    have hh := sum_le_sum (s := univ) (fun u _ ↦ show (x u)^2 ≤ 2*x u by
      nlinarith [h.nn u,h.cap u])
    rw [← mul_sum,h.total] at hh
    unfold X; linarith
  have hX' : X x ≤ 4*δ^2 := by
    have hX' := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := x) (fun u _ ↦ h.nn u)
    rw [h.total] at hX'
    unfold X; linarith
  have hH : 0 ≤ 2*(τ (e i j))^2 := by positivity
  have hH' : 2*((ρ x e δ i j)^2-(ρ x e δ k l)^2)-4*(1-t)*δ ≤ 2*(τ (e i j))^2 := by
    linarith [h.gain hij ht (by linarith) hd hx',sq_nonneg (ρ x e δ k l)]
  have hf := h.five r i j hij
  exact ⟨fiveSum ht ht' hd hX hX' ha hH hH' hf,
    fun he ↦ fiveSum_eq ht ht' hd hX hX' ha hH hH' (hf.trans_eq he)⟩

lemma low {o : R} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : t ≤ δ)
    (hx : x o ≤ δ+t) (hx' : 0 < t → x o = δ+t)
    (hy : ∀ k, k ≠ o → t ≤ δ-x k) : Result univ Z := by
  obtain ⟨P,i,j,k,l,hij,-,hp,ha,ha',he,lo⟩ := h.lowData ht ht' hd hx hx' hy
  exact lowBranch (by rw [card_univ,h.six]) hp ht ht' ha ha' he lo
    fun r _ ↦ (h.lowSum ht ht' hd hx' hij ha' r).1

/-- The row with the largest deficit. -/
lemma largest : ∃ (o : R) (t : ℝ), 0 ≤ t ∧ x o ≤ δ+t ∧ (0 < t → x o = δ+t) ∧ t ≤ δ ∧
    ∀ k, k ≠ o → t ≤ δ-x k := by
  obtain ⟨o,_,hm⟩ := exists_max_image univ x (card_pos.mp (by rw [card_univ,h.six]; decide))
  let t := max 0 (x o - δ)
  have ht : 0 ≤ t := le_max_left _ _
  have hx : x o ≤ δ+t := by linarith [show x o-δ ≤ t from le_max_right _ _]
  have hx' (hp : 0 < t) : x o = δ+t := by
    unfold t at *
    rcases lt_max_iff.mp hp with g|g
    · linarith
    rw [max_eq_right g.le]; ring
  have hd : t ≤ δ := by
    have hh := single_le_sum (f := x) (fun u _ ↦ h.nn u) (mem_univ o)
    rw [h.total] at hh
    unfold t; apply max_le <;> linarith [h.nn o]
  have hy (k : R) (hk : k ≠ o) : t ≤ δ-x k := by
    unfold t; apply max_le <;> linarith [hm k (mem_univ _),(h.pair hk).1]
  exact ⟨o,t,ht,hx,hx',hd,hy⟩

theorem unrestricted : Result univ Z := by
  obtain ⟨o,t,ht,hx,hx',hd,hy⟩ := h.largest
  rcases le_total t (1/2) with hl|hl
  · exact h.low ht hl hd hx hx' hy
  · have he := hx' (by linarith)
    exact h.high hl (by linarith [h.cap o]) hd he

end Counts
#check @Counts.unrestricted
#print axioms Counts.unrestricted

open TwoInequalities
open scoped Classical
section
variable {I : Type*} {L : I → Type*} [Fintype I] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ}

def deficit (e : I → I → ℝ) (i : I) := 2 - ∑ j ∈ univ.erase i, e i j

/-- Only the three count inequalities are external inputs. -/
theorem six_of_estimates (sys : IsSystem G m) (hc : Fintype.card I = 6)
    (bounds : Estimates (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2)) :
    SecondInequality G m := by
  have H : Counts (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2) := by
    refine ⟨bounds,hc,?_,link_nonneg sys.nonneg,fun i j ↦ link_symm i j,?_,?_⟩
    · intro i
      exact sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase i))
        (fun j _ _ ↦ link_nonneg sys.nonneg i j)).trans (sum_link_le sys.nonneg sys.rows sys.load i))
    · intro i; unfold deficit; ring
    · ring
  obtain ⟨hp,hs⟩ := H.unrestricted
  exact ⟨fun i ↦ hp i (mem_univ i),hs⟩
end
#check @six_of_estimates
#print axioms six_of_estimates
