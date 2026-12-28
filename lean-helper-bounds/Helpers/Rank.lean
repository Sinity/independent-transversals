import Helpers.Chain
import MoreTransversals.Levels

/-!
# The probability of an obstruction

Every label is marked independently with probability `p`. If the marked labels of `S` have an
obstruction on faces of size `b`, then the first marked label of `S` is a pivot. The rank of its
partner is paid by the labels that remain.
-/

namespace Helpers

open Finset Transversals

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ}

open scoped Classical in
/-- The probability of an event for the set of marked labels. -/
noncomputable def pr (p : ℝ) (E : Finset V → Prop) : ℝ :=
  ∑ P, bern p P * if E P then 1 else 0

theorem pr_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset V → Prop) : 0 ≤ pr p E :=
  sum_nonneg fun P _ ↦ mul_nonneg (bern_nonneg h0 h1 P) (by split_ifs <;> norm_num)

theorem pr_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {E E' : Finset V → Prop} (h : ∀ P, E P → E' P) :
    pr p E ≤ pr p E' := by
  classical
  refine sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left ?_ (bern_nonneg h0 h1 P)
  by_cases e : E P
  · simp [e, h P e]
  · simp only [e, if_false]
    split_ifs <;> norm_num

theorem pr_or (h0 : 0 ≤ p) (h1 : p ≤ 1) (E E' : Finset V → Prop) :
    pr p (fun P ↦ E P ∨ E' P) ≤ pr p E + pr p E' := by
  classical
  rw [pr, pr, pr, ← sum_add_distrib]
  refine sum_le_sum fun P _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (bern_nonneg h0 h1 P)
  by_cases e : E P <;> by_cases e' : E' P <;> simp [e, e']

theorem pr_exists (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : ℕ → Finset V → Prop) (g : ℕ) :
    pr p (fun P ↦ ∃ s < g, E s P) ≤ ∑ s ∈ range g, pr p (E s) := by
  induction g with
  | zero => simp [pr]
  | succ g ih =>
    rw [sum_range_succ]
    refine (pr_mono h0 h1 (E' := fun P ↦ (∃ s < g, E s P) ∨ E g P) ?_).trans
      ((pr_or h0 h1 _ _).trans (by gcongr))
    rintro P ⟨s, hs, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact .inl ⟨s, hs, h⟩
    · exact .inr h

theorem bern_split (v : V) (P : Finset V) : bern p P =
    (if v ∈ P then p else 1 - p) * ∏ w ∈ univ.erase v, if w ∈ P then p else 1 - p := by
  rw [Palette.bern_eq]
  exact (mul_prod_erase univ (fun w ↦ if w ∈ P then p else 1 - p) (mem_univ v)).symm

/-- An event that does not depend on `v` is independent of the mark of `v`. -/
theorem pr_mark {E : Finset V → Prop} (v : V) (hE : ∀ P, E (insert v P) ↔ E (P.erase v)) :
    pr p (fun P ↦ v ∈ P ∧ E P) = p * pr p E ∧ pr p (fun P ↦ v ∉ P ∧ E P) = (1 - p) * pr p E := by
  classical
  let g : Finset V → ℝ := fun P ↦
    (∏ w ∈ univ.erase v, if w ∈ P then p else 1 - p) * if E P then 1 else 0
  have g1 (P : Finset V) : g (insert v P) = g (P.erase v) := by
    simp only [g, hE]
    congr 1
    refine prod_congr rfl fun w hw ↦ ?_
    simp [ne_of_mem_erase hw]
  have e1 : pr p (fun P ↦ v ∈ P ∧ E P) = p * ∑ P with v ∈ P, g P := by
    rw [pr, mul_sum, sum_filter]
    refine sum_congr rfl fun P _ ↦ ?_
    by_cases h : v ∈ P <;> simp [h, bern_split v P, g, mul_assoc]
  have e2 : pr p (fun P ↦ v ∉ P ∧ E P) = (1 - p) * ∑ P with v ∉ P, g P := by
    rw [pr, mul_sum, sum_filter]
    refine sum_congr rfl fun P _ ↦ ?_
    by_cases h : v ∈ P <;> simp [h, bern_split v P, g, mul_assoc]
  have e3 : ∑ P with v ∈ P, g P = ∑ P with v ∉ P, g P := by
    refine sum_bij' (fun P _ ↦ P.erase v) (fun P _ ↦ insert v P) ?_ ?_ ?_ ?_ ?_
    · intro P _; simp
    · intro P _; simp
    · intro P hP; exact insert_erase (mem_filter.1 hP).2
    · intro P hP; exact erase_insert (mem_filter.1 hP).2
    · intro P hP
      rw [← g1, insert_eq_of_mem (mem_filter.1 hP).2]
  have e4 : pr p E = pr p (fun P ↦ v ∈ P ∧ E P) + pr p (fun P ↦ v ∉ P ∧ E P) := by
    rw [pr, pr, pr, ← sum_add_distrib]
    refine sum_congr rfl fun P _ ↦ ?_
    by_cases h : v ∈ P <;> by_cases h' : E P <;> simp [h, h']
  rw [e4, e1, e2, e3]
  constructor <;> ring

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The labels that remain after the pivot found its partner at place `s` of the list `l`. -/
def left (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (l : List V) (s : ℕ) : Finset V :=
  {w ∈ S | (∀ y ∈ (l.drop s).head?, ¬ G.Adj y w) ∧ w ∉ l.drop s}

theorem left_card (hd : ∀ v, #{w | G.Adj v w} ≤ d) (S : Finset V) {l : List V} (hl : l.length ≤ d)
    {s : ℕ} (hs : s < l.length) : #S + s ≤ 2 * d + #(left G S l s) := by
  have hh : (l.drop s).head? = some l[s] := by simp [List.head?_drop, hs]
  have h1 : S \ left G S l s ⊆ ({w | G.Adj l[s] w} : Finset V) ∪ (l.drop s).toFinset := by
    intro w hw
    simp only [left, hh, mem_sdiff, mem_filter, Option.mem_def, Option.some.injEq,
      forall_eq'] at hw
    simp only [mem_union, mem_filter, mem_univ, true_and, List.mem_toFinset]
    tauto
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := hd l[s]
  have h4 := (l.drop s).toFinset_card_le
  rw [List.length_drop] at h4
  have h0 : left G S l s ⊆ S := filter_subset _ S
  have h5 := card_sdiff_add_card_eq_card h0
  omega

omit [Fintype V] in
theorem free_mark {S : Finset V} {x : V} (hx : x ∉ S) (P : Finset V) :
    S ∩ insert x P = S ∩ P.erase x := by
  ext w
  by_cases e : w = x
  · subst e; simp [hx]
  · simp [e]

/-- **The probability of an obstruction.** Here `ρ` is the price of a label and `p'` the
probability of a mark in the comparison. -/
theorem rank_bound {ρ p' D : ℝ} (hd : ∀ v, #{w | G.Adj v w} ≤ d) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hD : 0 ≤ D) (hp' : 0 ≤ p') (hp : 1 - p ≤ ρ * (1 - p'))
    (hD' : p ^ 2 ≤ D * p' * (1 - ρ)) (b : ℕ) (S : Finset V) :
    ρ ^ (2 * d * b) * pr p (fun P ↦ Obs G (S ∩ P) b) ≤ D ^ b * ρ ^ #S := by
  induction b generalizing S with
  | zero =>
    have h2 : ∀ S : Finset V, pr p (fun P ↦ S ∩ P = ∅) = (1 - p) ^ #S := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [pr, bern_sum]
      | insert v S hv ih =>
        have h3 := (pr_mark (p := p) (E := fun P ↦ S ∩ P = ∅) v fun P ↦ by
          rw [inter_insert_of_notMem hv, inter_erase, erase_eq_of_notMem (by simp [hv])]).2
        rw [card_insert_of_notMem hv, pow_succ', ← ih, ← h3]
        congr 1
        funext P
        by_cases e : v ∈ P
        · simp [e]
        · simp [e, insert_inter_of_notMem]
    rw [mul_zero, pow_zero, one_mul, pow_zero, one_mul]
    refine (pr_mono h0 h1 fun P h ↦ h.empty).trans ?_
    rw [h2]
    refine pow_le_pow_left₀ (by linarith) (hp.trans ?_) _
    nlinarith
  | succ b ih =>
    induction S using Finset.strongInduction with
    | H S ihS =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · have : pr p (fun P ↦ Obs G (∅ ∩ P) (b + 1)) = 0 := by
          refine sum_eq_zero fun P _ ↦ ?_
          rw [if_neg, mul_zero]
          intro h
          simpa using h.nonempty
        rw [this, mul_zero]
        positivity
      set l := (univ.filter (G.Adj v)).toList with hl
      have hl1 : l.length ≤ d := by rw [hl, length_toList]; exact hd v
      have hl2 (w : V) : G.Adj v w ↔ w ∈ l := by simp [hl]
      have cover (P : Finset V) (hP : Obs G (S ∩ P) (b + 1)) :
          (v ∉ P ∧ Obs G (S.erase v ∩ P) (b + 1)) ∨
          ∃ s < l.length, v ∈ P ∧ (∀ y ∈ (l.drop s).head?, y ∈ P) ∧ Obs G (left G S l s ∩ P) b := by
        by_cases hvP : v ∈ P
        swap
        · left
          refine ⟨hvP, ?_⟩
          rwa [erase_inter, erase_eq_of_notMem (by simp [hvP])]
        right
        obtain ⟨l₁, y, l₂, e, hy, b', hb, h2⟩ := hP.pivot (mem_inter.2 ⟨hv, hvP⟩) l
          (nodup_toList _) hl2
        obtain rfl : b = b' := by omega
        have e1 : l.drop l₁.length = y :: l₂ := by rw [e]; simp
        refine ⟨l₁.length, by rw [e]; simp, hvP, ?_, ?_⟩
        · rw [e1]; simpa using (mem_inter.1 hy).2
        · refine h2 _ fun w ↦ ?_
          simp only [left, e1, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
            mem_inter, mem_filter]
          tauto
      have term (s : ℕ) (hs : s < l.length) :
          ρ ^ (2 * d * (b + 1)) * pr p (fun P ↦ v ∈ P ∧ (∀ y ∈ (l.drop s).head?, y ∈ P) ∧
            Obs G (left G S l s ∩ P) b) ≤ p ^ 2 * (D ^ b * ρ ^ #S * ρ ^ s) := by
        have hh : (l.drop s).head? = some l[s] := by simp [List.head?_drop, hs]
        have a1 : G.Adj v l[s] := (hl2 _).2 (List.getElem_mem hs)
        have hvl : v ∉ left G S l s := by
          simp only [left, hh, mem_filter, Option.mem_def, Option.some.injEq, forall_eq']
          exact fun h ↦ h.2.1 a1.symm
        have hyl : l[s] ∉ left G S l s := by
          simp only [left, mem_filter]
          refine fun h ↦ h.2.2 ?_
          exact List.mem_of_mem_head? hh
        have free {x : V} (hx : x ∉ left G S l s) (P : Finset V) :
            Obs G (left G S l s ∩ insert x P) b ↔ Obs G (left G S l s ∩ P.erase x) b := by
          rw [free_mark hx]
        have e1 := (pr_mark (p := p) (E := fun P ↦ Obs G (left G S l s ∩ P) b) l[s]
          (free hyl)).1
        have e2 := (pr_mark (p := p) (E := fun P ↦ l[s] ∈ P ∧ Obs G (left G S l s ∩ P) b) v
          fun P ↦ by
            rw [free hvl]
            simp [a1.ne.symm]).1
        simp only [hh, Option.mem_def, Option.some.injEq, forall_eq']
        rw [e2, e1]
        have h2 := ih (left G S l s)
        have h3 := left_card hd S hl1 hs
        have h4 : ρ ^ (2 * d) * ρ ^ #(left G S l s) ≤ ρ ^ #S * ρ ^ s := by
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_of_le_one hρ hρ1.le h3
        calc
          _ = p ^ 2 * (ρ ^ (2 * d) *
              (ρ ^ (2 * d * b) * pr p (fun P ↦ Obs G (left G S l s ∩ P) b))) := by ring
          _ ≤ p ^ 2 * (ρ ^ (2 * d) * (D ^ b * ρ ^ #(left G S l s))) := by gcongr
          _ = p ^ 2 * (D ^ b * (ρ ^ (2 * d) * ρ ^ #(left G S l s))) := by ring
          _ ≤ p ^ 2 * (D ^ b * (ρ ^ #S * ρ ^ s)) := by gcongr
          _ = _ := by ring
      have first := ihS (S.erase v) (erase_ssubset hv)
      have e0 := (pr_mark (p := p) (E := fun P ↦ Obs G (S.erase v ∩ P) (b + 1)) v fun P ↦ by
        rw [free_mark (notMem_erase v S)]).2
      have hS : ρ * ρ ^ #(S.erase v) = ρ ^ #S := by
        rw [← pow_succ', card_erase_add_one hv]
      have geo : (1 - ρ) * ∑ s ∈ range l.length, ρ ^ s ≤ 1 := by
        have := mul_neg_geom_sum ρ l.length
        rw [this]
        linarith [pow_nonneg hρ l.length]
      have hgeo : p ^ 2 * ∑ s ∈ range l.length, ρ ^ s ≤ D * p' := by
        refine le_of_mul_le_mul_left ?_ (sub_pos.2 hρ1)
        calc
          _ = p ^ 2 * ((1 - ρ) * ∑ s ∈ range l.length, ρ ^ s) := by ring
          _ ≤ p ^ 2 * 1 := by gcongr
          _ ≤ D * p' * (1 - ρ) := by rw [mul_one]; exact hD'
          _ = _ := by ring
      have hw : 0 ≤ ρ ^ (2 * d * (b + 1)) := by positivity
      calc
        _ ≤ ρ ^ (2 * d * (b + 1)) * (pr p (fun P ↦ v ∉ P ∧ Obs G (S.erase v ∩ P) (b + 1)) +
            ∑ s ∈ range l.length, pr p (fun P ↦ v ∈ P ∧ (∀ y ∈ (l.drop s).head?, y ∈ P) ∧
              Obs G (left G S l s ∩ P) b)) := by
          refine mul_le_mul_of_nonneg_left ?_ hw
          refine (pr_mono h0 h1 cover).trans ((pr_or h0 h1 _ _).trans ?_)
          exact add_le_add_right (pr_exists h0 h1 _ _) _
        _ = (1 - p) * (ρ ^ (2 * d * (b + 1)) * pr p (fun P ↦ Obs G (S.erase v ∩ P) (b + 1))) +
            ∑ s ∈ range l.length, ρ ^ (2 * d * (b + 1)) * pr p (fun P ↦ v ∈ P ∧
              (∀ y ∈ (l.drop s).head?, y ∈ P) ∧ Obs G (left G S l s ∩ P) b) := by
          rw [e0, mul_add, mul_sum]
          ring
        _ ≤ (1 - p) * (D ^ (b + 1) * ρ ^ #(S.erase v)) +
            ∑ s ∈ range l.length, p ^ 2 * (D ^ b * ρ ^ #S * ρ ^ s) := by
          refine add_le_add (mul_le_mul_of_nonneg_left first (by linarith)) (sum_le_sum fun s hs ↦ ?_)
          exact term s (mem_range.1 hs)
        _ ≤ (ρ * (1 - p')) * (D ^ (b + 1) * ρ ^ #(S.erase v)) +
            D ^ b * ρ ^ #S * (p ^ 2 * ∑ s ∈ range l.length, ρ ^ s) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hp (by positivity)) (le_of_eq ?_)
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ ↦ by ring
        _ ≤ (ρ * (1 - p')) * (D ^ (b + 1) * ρ ^ #(S.erase v)) + D ^ b * ρ ^ #S * (D * p') := by
          gcongr
        _ = _ := by
          rw [← hS]
          ring

end Helpers
