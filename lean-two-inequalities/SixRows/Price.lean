import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Price
open Finset
variable {R : Type*} [DecidableEq R]

def p (J : Finset R) (a : R) : ℝ := if a ∈ J then 1 else 0
def u (J : Finset R) (a b : R) := p J a + p J b
def tau (x : ℝ) := max 0 (x - 1)
def clip (J : Finset R) (e : R → R → ℝ) (a b : R) :=
  if u J a b = 0 then max 0 (1 - e a b) else 1 - e a b
def K (J : Finset R) (e : R → R → ℝ) (a b c : R) :=
  p J a * clip J e b c + p J b * clip J e a c + p J c * clip J e a b
def deficit (J : Finset R) (e : R → R → ℝ) (a b : R) :=
  if u J a b = 1 then max 0 (3 * tau (e a b) - e a b) else 0

variable {S J F : Finset R} {e : R → R → ℝ} {a b c : R}

lemma bit (J : Finset R) (a : R) : p J a = 0 ∨ p J a = 1 := by
  unfold p
  split <;> simp

lemma lower (J : Finset R) (e : R → R → ℝ) (a b : R) :
    1 - e a b ≤ clip J e a b := by
  unfold clip
  split
  · exact le_max_right _ _
  · exact le_rfl

/-- Only the three incident pair bounds are needed. -/
theorem triangle (J : Finset R) (ha : e a b + e a c ≤ 2)
    (hb : e a b + e b c ≤ 2) (hc : e a c + e b c ≤ 2) :
    0 ≤ K J e a b c := by
  have lab := lower J e a b
  have lac := lower J e a c
  have lbc := lower J e b c
  have zero : ∀ i j, p J i = 0 → p J j = 0 → 0 ≤ clip J e i j := by
    intro i j hi hj
    simp [clip, u, hi, hj]
  rcases bit J a with ha'|ha' <;> rcases bit J b with hb'|hb' <;>
    rcases bit J c with hc'|hc' <;> simp only [K, ha', hb', hc', zero_mul, one_mul,
      zero_add, add_zero]
  · exact le_rfl
  · exact zero a b ha' hb'
  · exact zero a c ha' hc'
  · linarith
  · exact zero b c hb' hc'
  all_goals linarith

lemma three (J : Finset R) (hf : F.card = 3)
    (h : (∑ f ∈ F, e a f) ≤ 2 - e a b) :
    1 + e a b ≤ ∑ f ∈ F, clip J e a f := by
  refine le_trans ?_ (sum_le_sum fun f (_ : f ∈ F) ↦ lower J e a f)
  rw [sum_sub_distrib, sum_const, hf]
  norm_num
  linarith

theorem starLower (J : Finset R) (hf : F.card = 3)
    (ha : (∑ f ∈ F, e a f) ≤ 2 - e a b)
    (hb : (∑ f ∈ F, e b f) ≤ 2 - e a b) :
    u J a b * (1 + e a b) + (∑ f ∈ F, p J f) * clip J e a b ≤
      ∑ f ∈ F, K J e a b f := by
  have h : 1 + e a b ≤ ∑ f ∈ F, clip J e b f := by
    refine le_trans ?_ (sum_le_sum fun f (_ : f ∈ F) ↦ lower J e b f)
    rw [sum_sub_distrib, sum_const, hf]
    norm_num
    linarith
  simp only [K, sum_add_distrib, ← mul_sum, ← sum_mul, u, add_mul]
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left h (by rcases bit J a with h'|h' <;> simp [h']))
    (mul_le_mul_of_nonneg_left (three J hf ha) (by rcases bit J b with h'|h' <;> simp [h']))) _

lemma shortfall {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3) (he : 0 ≤ e a b)
    (h2 : e a b ≤ 2) (J : Finset R) :
    u J a b - deficit J e a b ≤ u J a b * (1 + e a b) + t * clip J e a b := by
  have hu : u J a b = 0 ∨ u J a b = 1 ∨ u J a b = 2 := by
    rcases bit J a with ha|ha <;> rcases bit J b with hb|hb <;> norm_num [u,ha,hb]
  rcases hu with h|h|h
  · simp [deficit,clip,h,mul_nonneg ht (le_max_left (0 : ℝ) (1-e a b))]
  · have aux := mul_le_mul_of_nonneg_left (lower J e a b) ht
    have cap := mul_le_mul_of_nonneg_right ht' (le_max_left (0 : ℝ) (e a b - 1))
    have aux' := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (e a b - 1)) ht
    simp only [deficit,h,ite_true,tau]
    linarith [le_max_right (0 : ℝ) (3 * max 0 (e a b - 1) - e a b)]
  · have aux := mul_le_mul_of_nonneg_left (lower J e a b) ht
    norm_num [deficit,h]
    by_cases h' : e a b ≤ 1
    · linarith [mul_nonneg ht (sub_nonneg.mpr h')]
    · linarith [mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr (le_of_not_ge h'))]

structure Caps (S : Finset R) (e : R → R → ℝ) : Prop where
  nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ e i j
  sym : ∀ i ∈ S, ∀ j ∈ S, e i j = e j i
  deg : ∀ i ∈ S, (∑ j ∈ S, e i j) ≤ 2

lemma Caps.rest (C : Caps S e) (ha : a ∈ S) (hb : b ∈ S) (hf : F ⊆ S.erase b) :
    (∑ f ∈ F, e a f) ≤ 2 - e a b := by
  calc
    _ ≤ ∑ f ∈ S.erase b, e a f :=
      sum_le_sum_of_subset_of_nonneg hf fun f h _ ↦ C.nn a ha f (mem_erase.mp h).2
    _ ≤ _ := by rw [sum_erase_eq_sub hb]; linarith [C.deg a ha]

omit [DecidableEq R] in
lemma Caps.edge (C : Caps S e) (ha : a ∈ S) (hb : b ∈ S) : e a b ≤ 2 := by
  exact (single_le_sum (fun j hj ↦ C.nn a ha j hj) hb).trans (C.deg a ha)

lemma Caps.two (C : Caps S e) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hne : c ≠ b) : e a b + e a c ≤ 2 := by
  have h := C.rest ha hb (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,hc⟩))
  rw [sum_singleton] at h
  linarith

theorem K_nonneg (C : Caps S e) (J : Finset R) (ha : a ∈ S) (hb : b ∈ S.erase a)
    (hc : c ∈ (S.erase a).erase b) : 0 ≤ K J e a b c := by
  obtain ⟨ba,hb'⟩ := mem_erase.mp hb
  obtain ⟨cb,hc'⟩ := mem_erase.mp hc
  obtain ⟨ca,hc''⟩ := mem_erase.mp hc'
  apply triangle J (C.two ha hb' hc'' cb)
  · rw [C.sym a ha b hb']
    exact C.two hb' ha hc'' ca
  · rw [C.sym a ha c hc'', C.sym b hb' c hc'']
    exact C.two hc'' ha hb' ba

lemma indicators (J F : Finset R) : (∑ f ∈ F, p J f) = ((F ∩ J).card : ℝ) := by
  simp [p]

theorem star (C : Caps S e) (J : Finset R) (ha : a ∈ S) (hb : b ∈ S)
    (hf : F.card = 3) (sub : F ⊆ (S.erase a).erase b) :
    u J a b - deficit J e a b ≤ ∑ f ∈ F, K J e a b f := by
  have da := C.rest ha hb (F := F) (by
    intro f h
    obtain ⟨ne,mem⟩ := mem_erase.mp (sub h)
    exact mem_erase.mpr ⟨ne,(mem_erase.mp mem).2⟩)
  have db := C.rest hb ha (sub.trans (erase_subset _ _))
  rw [C.sym b hb a ha] at db
  refine le_trans (shortfall ?_ ?_ (C.nn a ha b hb) (C.edge ha hb) J)
    (starLower J hf da db)
  · rw [indicators]; exact Nat.cast_nonneg _
  · rw [indicators]
    exact_mod_cast (card_le_card inter_subset_left).trans hf.le

def bump (J : Finset R) (e : R → R → ℝ) (a b : R) :=
  clip J e a b - (1 - e a b)

lemma bump_eq (J : Finset R) (e : R → R → ℝ) (a b : R) :
    bump J e a b = if u J a b = 0 then tau (e a b) else 0 := by
  unfold bump clip tau
  split
  · rcases le_total (e a b) 1 with h|h
    · rw [max_eq_right (by linarith : 0 ≤ 1 - e a b),
        max_eq_left (by linarith : e a b - 1 ≤ 0)]; ring
    · rw [max_eq_left (by linarith : 1 - e a b ≤ 0),
        max_eq_right (by linarith : 0 ≤ e a b - 1)]; ring
  · ring

lemma deficit_le (J : Finset R) (he : 0 ≤ e a b) (h2 : e a b ≤ 2) :
    deficit J e a b ≤ tau (e a b) := by
  unfold deficit tau
  split
  · apply max_le (le_max_left _ _)
    rcases le_total (e a b) 1 with h|h
    · rw [max_eq_left (by linarith : e a b - 1 ≤ 0)]; linarith
    · rw [max_eq_right (by linarith : 0 ≤ e a b - 1)]; linarith
  · exact le_max_left _ _

/-- After reserving H for five deletions, both cases have coefficient 4-2u.
Even the weaker star mass cap 3 (in place of 8/27) suffices. -/
theorem budget (J : Finset R) (he : 0 ≤ e a b) (h2 : e a b ≤ 2)
    {w t : ℝ} (hw : w ≤ 6) (ht : t ≤ 3) :
    2/3 * (bump J e a b * w + deficit J e a b * t) ≤
      (4 - 2 * u J a b) * (e a b * tau (e a b)) := by
  have hn : 0 ≤ tau (e a b) := le_max_left _ _
  have credit : tau (e a b) ≤ e a b * tau (e a b) := by
    rcases le_total (e a b) 1 with h|h
    · simp [tau, max_eq_left (by linarith : e a b - 1 ≤ 0)]
    · exact le_mul_of_one_le_left hn h
  have hu : u J a b = 0 ∨ u J a b = 1 ∨ u J a b = 2 := by
    rcases bit J a with ha|ha <;> rcases bit J b with hb|hb <;> norm_num [u,ha,hb]
  rw [bump_eq]
  rcases hu with h|h|h
  · norm_num [h,deficit]
    linarith [mul_le_mul_of_nonneg_left hw hn]
  · have dn : 0 ≤ deficit J e a b := by
      simp [deficit,h]
    norm_num [h]
    linarith [mul_le_mul_of_nonneg_left ht dn, deficit_le J he h2]
  · norm_num [h,deficit]

/-- Only the moment estimates used by the prices. -/
structure Moments (M : R → Finset R → ℝ) : Prop where
  wedge : ∀ i F, F.card = 2 → M i F ≤ 1/2
  star : ∀ i F, F.card = 3 → 0 ≤ M i F ∧ M i F ≤ 1/2

variable {M : R → Finset R → ℝ}

/-- A is the four rows outside the unused pair. Index i is the centre,
c is the deletion, and the two remaining rows are wedge leaves. -/
def wedges (J A : Finset R) (M : R → Finset R → ℝ) :=
  ∑ i ∈ A, ∑ c ∈ A.erase i, p J c * M i ((A.erase i).erase c)

def stars (A : Finset R) (M : R → Finset R → ℝ) := ∑ i ∈ A, M i (A.erase i)

lemma wedge_cap (m : Moments M) (J : Finset R) (h : F.card = 4) :
    wedges J F M ≤ 6 := by
  calc
    _ ≤ ∑ _i ∈ F, (3/2 : ℝ) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hc : (F.erase i).card = 3 := by rw [card_erase_of_mem hi,h]
      calc
        _ ≤ ∑ _c ∈ F.erase i, (1/2 : ℝ) := by
          refine sum_le_sum fun c hc' ↦ ?_
          rcases bit J c with h'|h'
          · norm_num [h']
          · rw [h',one_mul]
            exact m.wedge i _ (by rw [card_erase_of_mem hc',hc])
        _ = _ := by rw [sum_const,hc]; norm_num
    _ = _ := by rw [sum_const,h]; norm_num

lemma star_cap (m : Moments M) (h : F.card = 4) : stars F M ≤ 2 := by
  calc
    _ ≤ ∑ _i ∈ F, (1/2 : ℝ) :=
      sum_le_sum fun i hi ↦ (m.star i _ (by rw [card_erase_of_mem hi,h])).2
    _ = _ := by rw [sum_const,h]; norm_num

/-- Net star receipts after paying u per star and restoring raw wedge prices. -/
def net (J : Finset R) (e : R → R → ℝ) (M : R → Finset R → ℝ)
    (a b : R) (A : Finset R) :=
  (∑ i ∈ A, ((∑ f ∈ A.erase i, K J e a b f) - u J a b) * M i (A.erase i)) -
    bump J e a b * wedges J A M

lemma pair_pay (C : Caps S e) (m : Moments M) (J : Finset R)
    (ha : a ∈ S) (hb : b ∈ S.erase a) (hs : S.card = 6) :
    0 ≤ (4 - 2 * u J a b) * (e a b * tau (e a b)) +
        2/3 * net J e M a b ((S.erase a).erase b) := by
  let A := (S.erase a).erase b
  have hc : A.card = 4 := by unfold A; rw [card_erase_of_mem hb, card_erase_of_mem ha,hs]
  have hb' := (mem_erase.mp hb).2
  have pay := budget J (C.nn a ha b hb') (C.edge ha hb') (wedge_cap m J hc)
    ((star_cap m hc).trans (by norm_num : (2 : ℝ) ≤ 3))
  have recpt : -deficit J e a b * stars A M ≤
      ∑ i ∈ A, ((∑ f ∈ A.erase i, K J e a b f) - u J a b) * M i (A.erase i) := by
    unfold stars
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    have hf : (A.erase i).card = 3 := by rw [card_erase_of_mem hi,hc]
    apply mul_le_mul_of_nonneg_right _ (m.star i _ hf).1
    linarith only [star C J ha hb' hf (erase_subset i A)]
  change 0 ≤ _ + 2/3 * net J e M a b A
  unfold net
  linarith only [pay,recpt]

def pairs (S : Finset R) (g : R → R → ℝ) :=
  (∑ a ∈ S, ∑ b ∈ S.erase a, g a b) / 2

/-- Both sides count unordered pairs by half the ordered sum. -/
theorem aggregate (C : Caps S e) (m : Moments M) (hs : S.card = 6)
    (hk : J.card = 4 ∨ J.card = 5) :
    (if J.card = 5 then 1 else 0 : ℝ) * pairs S (fun a b ↦ e a b * tau (e a b)) ≤
    pairs S (fun a b ↦ ((J.card : ℝ) - 2 * u J a b) * (e a b * tau (e a b))) +
      2/3 * pairs S (fun a b ↦ net J e M a b ((S.erase a).erase b)) := by
  have h : (J.card : ℝ) = 4 + (if J.card = 5 then 1 else 0 : ℝ) := by
    rcases hk with h|h <;> norm_num [h]
  unfold pairs
  simp only [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
  rw [h]
  linarith only [pair_pay C m J ha hb hs]

/-- Sharp at a mass-two link. Exactly one endpoint and all three leaves
are selected. Both endpoints have zero remaining degree. -/
theorem sharp (ha : p J a = 1) (hb : p J b = 0) (he : e a b = 2)
    (hf : F.card = 3) (leaves : ∀ f ∈ F, p J f = 1 ∧ e a f = 0 ∧ e b f = 0) :
    deficit J e a b = 1 ∧ (∑ f ∈ F, K J e a b f) = u J a b - 1 ∧ F.Nonempty := by
  refine ⟨by norm_num [deficit,u,ha,hb,tau,he], ?_, card_pos.mp (by rw [hf]; decide)⟩
  rw [show u J a b - 1 = 0 by simp [u,ha,hb]]
  refine sum_eq_zero fun f h ↦ ?_
  obtain ⟨h1,h2,h3⟩ := leaves f h
  norm_num [K,clip,u,ha,hb,he,h1,h2,h3]

#print axioms triangle
#print axioms K_nonneg
#print axioms starLower
#print axioms star
#print axioms deficit_le
#print axioms budget
#print axioms pair_pay
#print axioms aggregate
#print axioms sharp
end Price
