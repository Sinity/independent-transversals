import System
import HiddenA

/-!
# The law of a row forest

`TreeLaw S A F` says that `F` is the density of a law on the rows `A` built by adding one row after
the other, each coupled to at most one earlier row. `Rule` lists the closure properties of a class
of weights that the induction needs, and `Rule.bound` is the induction, which removes a leaf.
-/

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]

inductive TreeLaw (S : Sys I L) : Finset I → ((I → L) → ℝ) → Prop
  | one (i : I) : TreeLaw S {i} (fun _ => 1)
  | leaf {A : Finset I} {F : (I → L) → ℝ} (h : TreeLaw S A F) (p l : I) (hp : p ∈ A)
      (hl : l ∉ A) (sep : ∀ q ∈ A, q ≠ p → ∀ x y, ¬ S.C q x l y) (P : (S.link p l).Pot) :
      TreeLaw S (insert l A) (fun z => F z * P.f (z p) (z l))

/-- What the induction needs from a class of row weights. `Adm a l w`: for the row weights `a` and
free loads `l` the weight `w` is admissible. -/
structure Rule (L : Type*) [Fintype L] (κ : ℝ)
    (Adm : (L → ℝ) → (L → ℝ) → (L → ℝ) → Prop) : Prop where
  nonneg : ∀ {a l w}, Adm a l w → ∀ x, 0 ≤ w x
  mono : ∀ {a l l' w}, (∀ x, l x ≤ l' x) → Adm a l w → Adm a l' w
  single : ∀ {a l w : L → ℝ}, (∀ x, 0 ≤ a x) → ∑ x, a x = 1 → (∀ x, 0 ≤ l x) →
    (∀ x, l x ≤ 1 / 2) → Adm a l w → (∑ x, a x * w x) / 2 ≤ κ
  visible : ∀ (Λ : Link L L) (P : Λ.Pot) {l V Z : L → ℝ}, (∀ x, 0 ≤ l x) →
    (∀ x, l x + Λ.u x ≤ 1 / 2) → Adm Λ.α l V → Adm Λ.β (fun y => 1 / 2 - Λ.v y) Z →
    Adm Λ.α (fun x => l x + Λ.u x) (fun x => V x * ((∑ y, Λ.β y * (P.f x y ^ 2 * Z y)) / 2))
  hidden : ∀ (Λ : Link L L) (P : Λ.Pot) {Z : L → ℝ}, Adm Λ.β (fun y => 1 / 2 - Λ.v y) Z →
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∃ W : L → ℝ, Adm Λ.α Λ.u W ∧ ∀ p : L → ℝ, (∀ x, 0 ≤ p x) →
      (∑ y, Λ.β y * (Z y * P.adj p y ^ 2)) / 2
        ≤ θ * ((∑ x, Λ.α x * (W x * p x ^ 2)) / 2) + (1 - θ) * (∑ x, Λ.α x * p x) ^ 2

namespace TreeLaw
variable {S : Sys I L} {A : Finset I} {F : (I → L) → ℝ}

lemma dep (h : TreeLaw S A F) : Sys.Dep A F := by
  induction h with
  | one i => exact fun _ _ _ => rfl
  | leaf h p l hp hl sep P ih =>
    intro z z' hz
    simp only
    rw [ih z z' fun i hi => hz i (mem_insert_of_mem hi), hz p (mem_insert_of_mem hp),
      hz l (mem_insert_self _ _)]

lemma nonneg (h : TreeLaw S A F) (z : I → L) : 0 ≤ F z := by
  induction h with
  | one i => exact zero_le_one
  | leaf h p l hp hl sep P ih => exact mul_nonneg ih (P.f0 _ _)

lemma le (h : TreeLaw S A F) (z : I → L) : F z ≤ 4 ^ A.card := by
  induction h with
  | one i => simp
  | leaf h p l hp hl sep P ih =>
    rw [card_insert_of_notMem hl, pow_succ]
    exact mul_le_mul ih (P.f_le _ _) (P.f0 _ _) (by positivity)

lemma indep (h : TreeLaw S A F) (z : I → L) (hz : F z ≠ 0) :
    ∀ i ∈ A, ∀ j ∈ A, ¬ S.C i (z i) j (z j) := by
  induction h with
  | one i =>
    intro a ha b hb
    rw [mem_singleton] at ha hb
    subst ha; subst hb
    exact S.irr _ _ _
  | leaf h p l hp hl sep P ih =>
    have h1 := left_ne_zero_of_mul hz
    have h2 := right_ne_zero_of_mul hz
    have key : ∀ q ∈ _, ¬ S.C q (z q) l (z l) := fun q hq => by
      by_cases hqp : q = p
      · subst hqp
        exact fun hC => h2 (P.f_conflict hC)
      · exact sep q hq hqp _ _
    intro a ha b hb
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact S.irr _ _ _
    · exact fun hC => key b hb' (S.symm _ _ _ _ hC)
    · exact key a ha'
    · exact ih h1 a ha' b hb'

/-- Adding a leaf does not change the marginal on earlier rows. -/
lemma M_old (hF : Sys.Dep A F) {p l : I} (hp : p ∈ A) (hl : l ∉ A) (P : (S.link p l).Pot)
    {T : Finset I} (hT : l ∉ T) (y : I → L) :
    S.M T (fun z => F z * P.f (z p) (z l)) y = S.M T F y := by
  have hpl : p ≠ l := fun h => hl (h ▸ hp)
  unfold Sys.M
  rw [S.E_update l]
  congr 1; funext z
  have e : ∀ x, S.α l x * (F (T.piecewise y (update z l x))
        * P.f (T.piecewise y (update z l x) p) (T.piecewise y (update z l x) l))
      = F (T.piecewise y z) * ((S.link p l).β x * P.f (T.piecewise y z p) x) := by
    intro x
    have h1 : T.piecewise y (update z l x) l = x := by
      rw [piecewise_eq_of_notMem _ _ _ hT, update_self]
    have h2 : ∀ i, i ≠ l → T.piecewise y (update z l x) i = T.piecewise y z i := fun i hi => by
      by_cases h : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h]
      · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h, update_of_ne hi]
    have h3 : F (T.piecewise y (update z l x)) = F (T.piecewise y z) :=
      hF _ _ fun i hi => h2 i fun h => hl (h ▸ hi)
    rw [h1, h2 p hpl, h3]
    change S.α l x * _ = _ * (S.α l x * _)
    ring
  simp only [e]
  rw [← mul_sum, P.row, mul_one]

/-- The marginal with a recorded leaf whose neighbour is recorded. -/
lemma M_visible (hF : Sys.Dep A F) {p l : I} (hl : l ∉ A) (P : (S.link p l).Pot)
    {T : Finset I} (hT : l ∈ T) (hpT : p ∈ T) (y : I → L) :
    S.M T (fun z => F z * P.f (z p) (z l)) y = P.f (y p) (y l) * S.M (T.erase l) F y := by
  rw [← S.M_erase hF hl]
  unfold Sys.M
  rw [← S.E_smul]
  congr 1; funext z
  change F (T.piecewise y z) * P.f (T.piecewise y z p) (T.piecewise y z l) = _
  rw [piecewise_eq_of_mem _ _ _ hT, piecewise_eq_of_mem _ _ _ hpT]; ring

/-- The marginal with a recorded leaf whose neighbour is hidden. -/
lemma M_hidden (hF : Sys.Dep A F) {p l : I} (hl : l ∉ A) (P : (S.link p l).Pot)
    {T : Finset I} (hT : l ∈ T) (hpT : p ∉ T) (y : I → L) :
    S.M T (fun z => F z * P.f (z p) (z l)) y
      = P.adj (fun x => S.M (insert p (T.erase l)) F (update y p x)) (y l) := by
  unfold Sys.M Link.Pot.adj
  rw [S.E_update p, S.E_sum]
  refine sum_congr rfl fun x _ => ?_
  change S.α p x * _ = S.α p x * _
  congr 1
  rw [← S.E_smul]
  congr 1; funext z
  have h1 : T.piecewise y (update z p x) p = x := by
    rw [piecewise_eq_of_notMem _ _ _ hpT, update_self]
  have h2 : T.piecewise y (update z p x) l = y l := piecewise_eq_of_mem _ _ _ hT
  have h3 : F (T.piecewise y (update z p x))
      = F ((insert p (T.erase l)).piecewise (update y p x) z) := by
    refine hF _ _ fun i hi => ?_
    have hil : i ≠ l := fun h => hl (h ▸ hi)
    by_cases h : i = p
    · subst h
      rw [h1, piecewise_eq_of_mem _ _ _ (mem_insert_self _ _), update_self]
    · by_cases h' : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ h',
          piecewise_eq_of_mem _ _ _ (mem_insert_of_mem (mem_erase.2 ⟨hil, h'⟩)), update_of_ne h]
      · rw [piecewise_eq_of_notMem _ _ _ h', update_of_ne h,
          piecewise_eq_of_notMem _ _ _ (by simp [h, h'])]
  change F (T.piecewise y (update z p x)) * P.f (T.piecewise y (update z p x) p)
    (T.piecewise y (update z p x) l) = _
  rw [h1, h2, h3]; ring

/-- The rows are uniform. -/
lemma marg (h : TreeLaw S A F) : ∀ i ∈ A, ∀ y, S.M {i} F y = 1 := by
  induction h with
  | one i => intro _ _ y; exact S.E_const 1
  | @leaf A F h p l hp hl sep P ih =>
    intro i hi y
    rcases mem_insert.1 hi with rfl | hi'
    · have hpl : p ∉ ({i} : Finset I) := fun h' => hl (mem_singleton.1 h' ▸ hp)
      rw [M_hidden h.dep hl P (mem_singleton_self _) hpl]
      have e : ({i} : Finset I).erase i = ∅ := by simp
      simp only [e, insert_empty_eq, ih p hp]
      unfold Link.Pot.adj
      simp only [mul_one]
      exact P.col _
    · have hil : l ∉ ({i} : Finset I) := fun h' => hl (mem_singleton.1 h' ▸ hi')
      rw [M_old h.dep hp hl P hil]
      exact ih i hi' y

end TreeLaw

namespace Rule
variable {κ : ℝ} {Adm : (L → ℝ) → (L → ℝ) → (L → ℝ) → Prop} (R : Rule L κ Adm) {S : Sys I L}
  {A : Finset I} {F : (I → L) → ℝ}
include R

omit R [Fintype I] [Fintype L] in
lemma prod_erase_update {T : Finset I} {l : I} (hl : l ∈ T) (w : I → L → ℝ) (y : I → L) (x : L) :
    ∏ r ∈ T, w r (update y l x r) = w l x * ∏ r ∈ T.erase l, w r (y r) := by
  rw [← mul_prod_erase T _ hl, update_self]
  congr 1
  exact prod_congr rfl fun r hr => by rw [update_of_ne (ne_of_mem_erase hr)]

omit R [Fintype I] [Fintype L] in
lemma prod_update_weight {T : Finset I} {p : I} (hp : p ∈ T) (w : I → L → ℝ) (m : L → ℝ)
    (y : I → L) : ∏ r ∈ T, update w p (fun x => w p x * m x) r (y r)
      = (∏ r ∈ T, w r (y r)) * m (y p) := by
  rw [← mul_prod_erase T _ hp, ← mul_prod_erase T (fun r => w r (y r)) hp, update_self]
  have : ∏ r ∈ T.erase p, update w p (fun x => w p x * m x) r (y r)
      = ∏ r ∈ T.erase p, w r (y r) :=
    prod_congr rfl fun r hr => by rw [update_of_ne (ne_of_mem_erase hr)]
  rw [this]; ring

omit R in
lemma en_visible (hF : Sys.Dep A F) {p l : I} (hp : p ∈ A) (hl : l ∉ A) (P : (S.link p l).Pot)
    {T : Finset I} (hT : l ∈ T) (hpT : p ∈ T) (w : I → L → ℝ) :
    S.en T (fun z => F z * P.f (z p) (z l)) w
      = S.en (T.erase l) F (update w p fun x => w p x
          * ((∑ y, (S.link p l).β y * (P.f x y ^ 2 * w l y)) / 2)) := by
  have hpl : p ≠ l := fun h => hl (h ▸ hp)
  have hpR : p ∈ T.erase l := mem_erase.2 ⟨hpl, hpT⟩
  unfold Sys.en
  rw [← card_erase_add_one hT, pow_succ, S.E_update l, mul_assoc, ← S.E_smul]
  congr 2; funext y
  rw [prod_update_weight hpR]
  have e : ∀ x, S.α l x * (S.M T (fun z => F z * P.f (z p) (z l)) (update y l x) ^ 2
        * ∏ r ∈ T, w r (update y l x r))
      = (S.M (T.erase l) F y ^ 2 * ∏ r ∈ T.erase l, w r (y r))
        * ((S.link p l).β x * (P.f (y p) x ^ 2 * w l x)) := by
    intro x
    rw [TreeLaw.M_visible hF hl P hT hpT, S.M_update (notMem_erase l T),
      prod_erase_update hT, update_self, update_of_ne hpl]
    change S.α l x * _ = _ * (S.α l x * _)
    ring
  simp only [e]
  rw [← mul_sum]; ring

omit R in
lemma en_insert {Q : Finset I} {p : I} (hp : p ∉ Q) (w : I → L → ℝ) (W : L → ℝ) :
    S.en (insert p Q) F (update w p W) = (1 / 2) ^ Q.card * S.E (fun y =>
      (∏ r ∈ Q, w r (y r)) * ((∑ x, S.α p x *
        (W x * S.M (insert p Q) F (update y p x) ^ 2)) / 2)) := by
  unfold Sys.en
  rw [card_insert_of_notMem hp, pow_succ, S.E_update p, mul_assoc, ← S.E_smul]
  congr 2; funext y
  have e : ∀ x, S.α p x * (S.M (insert p Q) F (update y p x) ^ 2
        * ∏ r ∈ insert p Q, update w p W r (update y p x r))
      = (∏ r ∈ Q, w r (y r)) * (S.α p x * (W x * S.M (insert p Q) F (update y p x) ^ 2)) := by
    intro x
    rw [prod_insert hp, update_self, update_self]
    have : ∏ r ∈ Q, update w p W r (update y p x r) = ∏ r ∈ Q, w r (y r) :=
      prod_congr rfl fun r hr => by
        have : r ≠ p := fun h => hp (h ▸ hr)
        rw [update_of_ne this, update_of_ne this]
    rw [this]; ring
  simp only [e]
  rw [← mul_sum]; ring

/-- **The induction.** Every nonempty set of rows has energy at most `κ`, for all admissible
weights for the free loads. -/
theorem bound (h : TreeLaw S A F) : ∀ T ⊆ A, T.Nonempty → ∀ w : I → L → ℝ,
    (∀ r ∈ T, Adm (S.α r) (S.free A r) (w r)) → S.en T F w ≤ κ := by
  induction h with
  | one i =>
    intro T hT hne w hw
    have hTi : T = {i} := (subset_singleton_iff.1 hT).resolve_left hne.ne_empty
    subst hTi
    have h1 := R.single (S.α0 i) (S.α1 i) (S.free0 _ i) (S.free_le _ i)
      (hw i (mem_singleton_self i))
    refine le_trans (le_of_eq ?_) h1
    unfold Sys.en Sys.M
    simp only [S.E_const, card_singleton, prod_singleton, one_pow, one_mul, pow_one]
    rw [S.E_row i (w i)]; ring
  | @leaf A F h p l hp hl sep P ih =>
    intro T hT hne w hw
    have hpl : p ≠ l := fun h => hl (h ▸ hp)
    have hF := h.dep
    have fr : ∀ r x, S.free (insert l A) r x ≤ S.free A r x := fun r x => by
      rw [S.free_insert hl]; linarith [S.ld0 r x l]
    by_cases hlT : l ∈ T
    swap
    · -- the leaf is not recorded
      have hTA : T ⊆ A := fun r hr => (mem_insert.1 (hT hr)).resolve_left fun h' => hlT (h' ▸ hr)
      have e : S.en T (fun z => F z * P.f (z p) (z l)) w = S.en T F w := by
        unfold Sys.en
        simp only [TreeLaw.M_old hF hp hl P hlT]
      rw [e]
      exact ih T hTA hne w fun r hr => R.mono (fr r) (hw r hr)
    have hRA : T.erase l ⊆ A := fun r hr =>
      (mem_insert.1 (hT (mem_of_mem_erase hr))).resolve_left (ne_of_mem_erase hr)
    have hZ : Adm (S.link p l).β (fun y => 1 / 2 - (S.link p l).v y) (w l) := by
      refine R.mono (fun y => ?_) (hw l hlT)
      rw [S.link_v]
      have h1 := single_le_sum (f := fun j => S.ld l y j) (fun j _ => S.ld0 l y j)
        (mem_insert_of_mem hp : p ∈ insert l A)
      unfold Sys.free; linarith
    by_cases hpT : p ∈ T
    · -- visible parent
      have hpR : p ∈ T.erase l := mem_erase.2 ⟨hpl, hpT⟩
      rw [en_visible hF hp hl P hlT hpT]
      refine ih _ hRA ⟨p, hpR⟩ _ fun r hr => ?_
      by_cases hrp : r = p
      · subst hrp
        rw [update_self]
        have h1 := R.visible (S.link r l) P (l := S.free (insert l A) r) (V := w r) (Z := w l)
          (S.free0 _ r) (fun x => by
            rw [S.free_insert hl, S.link_u]; linarith [S.free_le A r x]) (hw r hpT) hZ
        refine R.mono (fun x => le_of_eq ?_) h1
        rw [S.free_insert hl, S.link_u]; ring
      · rw [update_of_ne hrp]
        exact R.mono (fr r) (hw r (mem_of_mem_erase hr))
    · -- hidden parent
      have hpR : p ∉ T.erase l := fun h' => hpT (mem_of_mem_erase h')
      rcases (T.erase l).eq_empty_or_nonempty with hR | hR
      · -- only the leaf is recorded
        have hTl : T = {l} := by
          rw [← insert_erase hlT, hR, insert_empty_eq]
        subst hTl
        have h1 := R.single (S.α0 l) (S.α1 l) (S.free0 _ l) (S.free_le _ l) (hw l hlT)
        refine le_trans (le_of_eq ?_) h1
        unfold Sys.en
        have hm : ∀ y, S.M {l} (fun z => F z * P.f (z p) (z l)) y = 1 :=
          (TreeLaw.leaf h p l hp hl sep P).marg l (mem_insert_self _ _)
        simp only [hm, card_singleton, prod_singleton, one_pow, one_mul, pow_one]
        rw [S.E_row l (w l)]; ring
      · obtain ⟨θ, t0, t1, W, hW, hquad⟩ := R.hidden (S.link p l) P hZ
        have i1 := ih _ hRA hR w fun r hr => R.mono (fr r) (hw r (mem_of_mem_erase hr))
        have i2 := ih (insert p (T.erase l)) (insert_subset hp hRA) (insert_nonempty _ _)
          (update w p W) fun r hr => by
            by_cases hrp : r = p
            · subst hrp
              rw [update_self]
              refine R.mono (fun x => ?_) hW
              have h1 := S.free0 (insert l A) r x
              rw [S.free_insert hl] at h1
              rw [S.link_u]; linarith
            · rw [update_of_ne hrp]
              have hr' := (mem_insert.1 hr).resolve_left hrp
              exact R.mono (fr r) (hw r (mem_of_mem_erase hr'))
        set q : (I → L) → L → ℝ := fun y x => S.M (insert p (T.erase l)) F (update y p x) with hq
        have q0 : ∀ y x, 0 ≤ q y x := fun y x => S.M_nonneg h.nonneg _ _
        have e0 : S.en T (fun z => F z * P.f (z p) (z l)) w
            = (1 / 2) ^ (T.erase l).card * S.E (fun y => (∏ r ∈ T.erase l, w r (y r))
              * ((∑ x, (S.link p l).β x * (w l x * P.adj (q y) x ^ 2)) / 2)) := by
          unfold Sys.en
          rw [← card_erase_add_one hlT, pow_succ, S.E_update l, mul_assoc, ← S.E_smul]
          congr 2; funext y
          have e : ∀ x, S.α l x * (S.M T (fun z => F z * P.f (z p) (z l)) (update y l x) ^ 2
                * ∏ r ∈ T, w r (update y l x r))
              = (∏ r ∈ T.erase l, w r (y r))
                * ((S.link p l).β x * (w l x * P.adj (q y) x ^ 2)) := by
            intro x
            rw [TreeLaw.M_hidden hF hl P hlT hpT, prod_erase_update hlT, update_self]
            have : (fun x' => S.M (insert p (T.erase l)) F (update (update y l x) p x')) = q y := by
              funext x'
              simp only [hq]
              rw [update_comm hpl.symm, S.M_update]
              simp [hpl.symm]
            rw [this]
            change S.α l x * _ = _ * (S.α l x * _)
            ring
          simp only [e]
          rw [← mul_sum]; ring
        have e1 : S.en T (fun z => F z * P.f (z p) (z l)) w
            ≤ θ * S.en (insert p (T.erase l)) F (update w p W)
              + (1 - θ) * S.en (T.erase l) F w := by
          rw [e0, en_insert hpR]
          unfold Sys.en
          have hp2 : (0 : ℝ) ≤ (1 / 2) ^ (T.erase l).card := by positivity
          have e2 : θ * ((1 / 2) ^ (T.erase l).card * S.E (fun y =>
                (∏ r ∈ T.erase l, w r (y r)) * ((∑ x, S.α p x *
                  (W x * S.M (insert p (T.erase l)) F (update y p x) ^ 2)) / 2)))
              + (1 - θ) * ((1 / 2) ^ (T.erase l).card
                * S.E (fun y => S.M (T.erase l) F y ^ 2 * ∏ r ∈ T.erase l, w r (y r)))
              = (1 / 2) ^ (T.erase l).card * S.E (fun y =>
                θ * ((∏ r ∈ T.erase l, w r (y r)) * ((∑ x, S.α p x * (W x * q y x ^ 2)) / 2))
                + (1 - θ) * (S.M (T.erase l) F y ^ 2 * ∏ r ∈ T.erase l, w r (y r))) := by
            rw [S.E_add, S.E_smul, S.E_smul]; ring
          rw [e2]
          refine mul_le_mul_of_nonneg_left (S.E_mono fun y => ?_) hp2
          have w0 : 0 ≤ ∏ r ∈ T.erase l, w r (y r) := prod_nonneg fun r hr =>
            R.nonneg (hw r (mem_of_mem_erase hr)) _
          have h2 := mul_le_mul_of_nonneg_left (hquad (q y) (q0 y)) w0
          have h3 : S.M (T.erase l) F y = ∑ x, (S.link p l).α x * q y x := S.M_split hpR F y
          rw [h3]
          refine h2.trans (le_of_eq ?_)
          change (∏ r ∈ T.erase l, w r (y r)) * (θ * ((∑ x, S.α p x * (W x * q y x ^ 2)) / 2)
            + (1 - θ) * (∑ x, S.α p x * q y x) ^ 2) = _
          change _ = θ * ((∏ r ∈ T.erase l, w r (y r))
            * ((∑ x, S.α p x * (W x * q y x ^ 2)) / 2))
            + (1 - θ) * ((∑ x, S.α p x * q y x) ^ 2 * ∏ r ∈ T.erase l, w r (y r))
          ring
        calc _ ≤ _ := e1
          _ ≤ θ * κ + (1 - θ) * κ := add_le_add (mul_le_mul_of_nonneg_left i2 t0)
              (mul_le_mul_of_nonneg_left i1 (by linarith))
          _ = κ := by ring

end Rule

/-! ### The first class of weights -/

/-- weights at most `2/(2-l)` with mean at most one -/
def AdmA (a l w : L → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∀ x, w x * (2 - l x) ≤ 2) ∧ ∑ x, a x * w x ≤ 1

theorem ruleA : Rule L (1 / 2) (AdmA (L := L)) where
  nonneg h := h.1
  mono hl h := ⟨h.1, fun x => (mul_le_mul_of_nonneg_left (by linarith [hl x]) (h.1 x)).trans
    (h.2.1 x), h.2.2⟩
  single _ _ _ _ h := by linarith [h.2.2]
  visible Λ P l V Z l0 lu hV hZ := by
    have Z1 : ∀ y, Z y * (3 + 2 * Λ.v y) ≤ 4 := fun y => by linarith [hZ.2.1 y]
    have V1 : ∀ x, V x * (3 + 2 * Λ.u x) ≤ 4 := fun x => by
      have := mul_nonneg (hV.1 x) (show 0 ≤ 1 / 2 - Λ.u x - l x by linarith [lu x])
      linarith [hV.2.1 x]
    have m0 : ∀ x, 0 ≤ (∑ y, Λ.β y * (P.f x y ^ 2 * Z y)) / 2 := fun x =>
      div_nonneg (sum_nonneg fun y _ => mul_nonneg (Λ.β0 y)
        (mul_nonneg (sq_nonneg _) (hZ.1 y))) zero_le_two
    refine ⟨fun x => mul_nonneg (hV.1 x) (m0 x), fun x => ?_, ?_⟩
    · have h1 := P.visible_A hZ.1 Z1 x
      have h2 := mul_le_mul (hV.2.1 x) h1 (mul_nonneg (m0 x) (by linarith [Λ.u_le x])) zero_le_two
      have h3 := mul_nonneg (mul_nonneg (hV.1 x) (m0 x)) (mul_nonneg (l0 x) (Λ.u0 x))
      change V x * ((∑ y, Λ.β y * (P.f x y ^ 2 * Z y)) / 2) * (2 - (l x + Λ.u x)) ≤ 2
      linarith
    · have h := P.mean_A hV.1 hZ.1 V1 Z1 hV.2.2 hZ.2.2
      have e : ∑ x, Λ.α x * (V x * ((∑ y, Λ.β y * (P.f x y ^ 2 * Z y)) / 2))
          = Λ.dbl (fun x y => P.f x y ^ 2 * (V x * Z y)) / 2 := by
        unfold Link.dbl
        rw [sum_div]
        refine sum_congr rfl fun x _ => ?_
        have : ∀ y, Λ.α x * Λ.β y * (P.f x y ^ 2 * (V x * Z y))
            = Λ.α x * V x * (Λ.β y * (P.f x y ^ 2 * Z y)) := fun y => by ring
        simp only [this, ← mul_sum]; ring
      rw [e]; linarith
  hidden Λ P Z hZ := by
    obtain ⟨θ, t0, t1, W, h1, h2, h3, h4⟩ := P.hidden_A hZ.1
      (fun y => by linarith [hZ.2.1 y]) hZ.2.2
    exact ⟨θ, t0, t1, W, ⟨h1, h2, h3⟩, h4⟩

end
end Thick
