import Corners
noncomputable section
namespace Six
open Finset
variable {R : Type*} [DecidableEq R] {U P : Finset R} {o : R} {t A : ℝ}

lemma interpolate {a b c d e f g h i D E F p : ℝ}
    (l : Safe U (shape o P a b c) D 1) (r : Safe U (shape o P d e f) E 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : g = mix p a d) (hb : h = mix p b e)
    (hc : i = mix p c f) (hd : F = mix p D E) :
    Safe U (shape o P g h i) F 1 := by
  apply blend l r hp hp' _ hd (by unfold mix; linarith)
  intro x _
  unfold shape
  split_ifs <;> assumption

lemma small (o : R) (hu : U.card = 6) (hp : P.card ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (ha : 0 ≤ A) (ha' : A ≤ 1)
    (he : o ∈ P → A ≤ (1-t)^2) :
    Safe U (fun i ↦ 5+t+(if i ∈ P then -A else A)-(if i = o then 4*t else 0))
      (30+2*A+5*t) 1 := by
  have base : ∀ Q : Finset R, Q.card ≤ 2 →
      Safe U (shape o Q (5-3*t) (5+t) (5+t)) (30+5*t) 1 := by
    intro Q hq
    apply interpolate (corner o hu hq zero) (corner o hu hq half)
      (show 0 ≤ 2*t by linarith) (by linarith) <;> unfold mix <;> ring
  by_cases hm : o ∈ P
  · have hq : (P.erase o).card ≤ 1 := by rw [card_erase_of_mem hm]; omega
    let u := 1-3*t/2
    have hu' : 0 < u := by unfold u; linarith
    have hbound : A ≤ u := by unfold u; nlinarith [he hm]
    have right : Safe U (shape o (P.erase o) (5-3*t-u) (5+t-u) (5+t+u))
        (30+2*u+5*t) 1 := by
      apply interpolate (corner o hu hq end0) (corner o hu hq end1)
        (show 0 ≤ 2*t by linarith) (by linarith) <;> unfold mix u <;> ring
    have eq : (fun i ↦ 5+t+(if i ∈ P then -A else A)-(if i = o then 4*t else 0)) =
        shape o (P.erase o) (5-3*t-A) (5+t-A) (5+t+A) := by
      funext i
      by_cases hi : i = o
      · subst i; simp [shape,hm]; ring
      · simp [shape,hi]; split <;> ring
    rw [eq]
    apply interpolate (base _ (show (P.erase o).card ≤ 2 by omega)) right
      (div_nonneg ha hu'.le) ((div_le_one hu').mpr hbound) <;> unfold mix <;> field_simp <;> ring
  · have right : Safe U (shape o P (6-3*t) (4+t) (6+t)) (32+5*t) 1 := by
      apply interpolate (corner o hu hp off0) (corner o hu hp off1)
        (show 0 ≤ 2*t by linarith) (by linarith) <;> unfold mix <;> ring
    have eq : (fun i ↦ 5+t+(if i ∈ P then -A else A)-(if i = o then 4*t else 0)) =
        shape o P (5-3*t+A) (5+t-A) (5+t+A) := by
      funext i
      by_cases hi : i = o
      · subst i; simp [shape,hm]; ring
      · simp [shape,hi]; split <;> ring
    rw [eq]
    apply interpolate (base _ hp) right ha ha' <;> unfold mix <;> ring
