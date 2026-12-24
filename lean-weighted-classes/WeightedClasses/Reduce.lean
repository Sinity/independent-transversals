module

public import WeightedClasses.Terminal

/-!
# The bound for all matrices

`bound`: by induction, moving mass between two entries of a row in open columns, and merging the two
rows of a full column with two entries.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Move the mass `t` in row `i` from column `j` to column `l`. -/
def shift (p : ι → J → ℝ) (i : ι) (j l : J) (t : ℝ) : ι → J → ℝ :=
  Function.update p i fun c => p i c + ((if c = l then t else 0) - if c = j then t else 0)

/-- The number of entries, and after that the number of open columns. -/
def size (p : ι → J → ℝ) : ℕ :=
  (∑ j, arity p j) * (Fintype.card J + 1) + #{j | ∑ i, p i j < cap p j}

section Shift

variable {p : ι → J → ℝ} {i : ι} {j l : J} {t : ℝ}

omit [Fintype J] in
theorem shift_col (c : J) : ∑ a, shift p i j l t a c =
    ∑ a, p a c + ((if c = l then t else 0) - if c = j then t else 0) := by
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun a => p a c) (mem_univ i),
    shift, Function.update_self,
    sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]]
  ring

omit [Fintype ι] [Fintype J] in
/-- No new entries. -/
theorem shift_zero (hj : p i j ≠ 0) (hl : p i l ≠ 0) {a : ι} {c : J} (h : p a c = 0) :
    shift p i j l t a c = 0 := by
  by_cases ha : a = i
  · subst ha
    have h1 : c ≠ l := fun h' => hl (h' ▸ h)
    have h2 : c ≠ j := fun h' => hj (h' ▸ h)
    simp [shift, h, h1, h2]
  · rw [shift, Function.update_of_ne ha, h]

omit [Fintype J] in
theorem arity_le {q : ι → J → ℝ} (h : ∀ a c, p a c = 0 → q a c = 0) (c : J) :
    arity q c ≤ arity p c :=
  card_le_card fun a ha => mem_filter.mpr ⟨mem_univ a, fun h' => (mem_filter.mp ha).2 (h a c h')⟩

omit [Fintype J] in
theorem cap_le {q : ι → J → ℝ} (h : ∀ a c, p a c = 0 → q a c = 0) (c : J) : cap p c ≤ cap q c := by
  have := arity_le h c
  unfold cap
  split_ifs <;> first | omega | norm_num

theorem shift_valid (hp : Valid p) (hjl : j ≠ l) (hj : p i j ≠ 0) (hl : p i l ≠ 0) (t0 : 0 ≤ t)
    (h1 : t ≤ p i j) (h2 : ∑ a, p a l + t ≤ cap p l) : Valid (shift p i j l t) := by
  refine ⟨fun a c => ?_, fun a => ?_, fun c => ?_⟩
  · by_cases ha : a = i
    · subst ha
      rw [shift, Function.update_self]
      have := hp.nonneg a c
      by_cases hc : c = j
      · subst hc; simp [hjl]; exact h1
      · simp only [hc, ite_false, sub_zero]
        split_ifs <;> linarith
    · rw [shift, Function.update_of_ne ha]
      exact hp.nonneg a c
  · by_cases ha : a = i
    · subst ha
      rw [shift, Function.update_self]
      simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self,
        add_zero]
      exact hp.row a
    · rw [shift, Function.update_of_ne ha]
      exact hp.row a
  · refine le_trans ?_ (cap_le (fun a c => shift_zero hj hl) c)
    rw [shift_col]
    by_cases hc : c = l
    · subst hc; simp only [ite_true, hjl.symm, ite_false, sub_zero]; exact h2
    · have := hp.col c
      simp only [hc, ite_false]
      split_ifs <;> linarith

/-- The largest possible move makes the matrix smaller. -/
theorem shift_size (hjl : j ≠ l) (hj : p i j ≠ 0) (hl : p i l ≠ 0)
    (oj : ∑ a, p a j < cap p j) (ol : ∑ a, p a l < cap p l)
    (h : t = p i j ∨ ∑ a, p a l + t = cap p l) : size (shift p i j l t) < size p := by
  have z := fun a c => shift_zero (p := p) (t := t) (a := a) (c := c) hj hl
  have ar := arity_le z
  have le : ∑ c, arity (shift p i j l t) c ≤ ∑ c, arity p c := sum_le_sum fun c _ => ar c
  rcases le.lt_or_eq with h1 | h1
  · have h2 := card_le_univ {c | ∑ a, shift p i j l t a c < cap (shift p i j l t) c}
    have h3 := Nat.mul_le_mul_right (Fintype.card J + 1) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at h3
    unfold size
    omega
  -- the entries are the same, so column `l` is full now
  have same : ∀ c, arity (shift p i j l t) c = arity p c := fun c =>
    (sum_eq_sum_iff_of_le fun c _ => ar c).mp h1 c (mem_univ c)
  have same' : ∀ c, cap (shift p i j l t) c = cap p c := fun c => by rw [cap, cap, same]
  have h2 : ∑ a, p a l + t = cap p l := by
    refine h.resolve_left fun h2 => (same j).not_lt ?_
    have hsub : ({a | shift p i j l t a j ≠ 0} : Finset ι) ⊆ ({a | p a j ≠ 0} : Finset ι) :=
      fun a ha => mem_filter.mpr ⟨mem_univ a, fun h' => (mem_filter.mp ha).2 (z a j h')⟩
    refine card_lt_card (hsub.ssubset_of_mem_notMem (mem_filter.mpr ⟨mem_univ i, hj⟩)
      fun h' => (mem_filter.mp h').2 ?_)
    simp [shift, hjl, h2]
  have h3 : #{c | ∑ a, shift p i j l t a c < cap (shift p i j l t) c} <
      #{c | ∑ a, p a c < cap p c} := by
    refine card_lt_card ((ssubset_iff_of_subset fun c hc => ?_).mpr
      ⟨l, mem_filter.mpr ⟨mem_univ l, ol⟩, fun h' => ?_⟩)
    · have h4 := (mem_filter.mp hc).2
      rw [same', shift_col] at h4
      refine mem_filter.mpr ⟨mem_univ c, ?_⟩
      by_cases h5 : c = j
      · rw [h5]; exact oj
      · simp only [h5, ite_false, sub_zero] at h4
        split_ifs at h4 <;> linarith
    · have h4 := (mem_filter.mp h').2
      rw [same', shift_col] at h4
      simp only [ite_true, hjl.symm, ite_false, sub_zero] at h4
      linarith
  unfold size
  rw [h1]
  omega

end Shift

omit [Fintype ι] in
theorem sum_split [Fintype ι] {a b : ι} (hab : a ≠ b) (g : ι → ℝ) :
    ∑ i, g i = g a + g b + ∑ i ∈ univ.erase (⟨a, hab⟩ : {i // i ≠ b}), g i.1 := by
  rw [← add_sum_erase univ g (mem_univ b), sum_subtype (univ.erase b) (p := fun i => i ≠ b)
    (by simp) g, ← add_sum_erase univ (fun i : {i // i ≠ b} => g i.1) (mem_univ ⟨a, hab⟩)]
  ring

theorem merge_valid {p : ι → J → ℝ} (hp : Valid p) {a b : ι} (hab : a ≠ b) {c : J}
    (hc : p a c + p b c = 1) (hz : ∀ i, i ≠ a → i ≠ b → p i c = 0) : Valid (merge p a b c) := by
  have rowsum : ∀ i, ∑ j ∈ univ.erase c, p i j = 1 - p i c := fun i => by
    rw [← hp.row i, ← add_sum_erase univ (p i) (mem_univ c)]; ring
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold merge
    split_ifs
    exacts [le_rfl, add_nonneg (hp.nonneg _ _) (hp.nonneg _ _), hp.nonneg _ _]
  · rw [← add_sum_erase univ _ (mem_univ c)]
    by_cases hi : i.1 = a
    · rw [sum_congr rfl fun j hj => show merge p a b c i j = p a j + p b j by
        simp [merge, ne_of_mem_erase hj, hi], sum_add_distrib, rowsum, rowsum]
      simp only [merge, ite_true]
      linarith
    · rw [sum_congr rfl fun j hj => show merge p a b c i j = p i j by
        simp [merge, ne_of_mem_erase hj, hi], rowsum, hz i hi i.2]
      simp [merge]
  · by_cases hj : j = c
    · subst hj
      have : ∑ i, merge p a b j i j = 0 := sum_eq_zero fun i _ => by simp [merge]
      rw [this]
      unfold cap
      split_ifs <;> norm_num
    have e : ∑ i, merge p a b c i j = ∑ i, p i j := by
      rw [sum_split hab fun i => p i j, ← add_sum_erase univ _ (mem_univ (⟨a, hab⟩ : {i // i ≠ b}))]
      congr 1
      · simp [merge, hj]
      · refine sum_congr rfl fun i hi => ?_
        have hia : i.1 ≠ a := fun h => ne_of_mem_erase hi (Subtype.ext h)
        simp [merge, hj, hia]
    have ar : arity (merge p a b c) j ≤ arity p j := by
      refine card_le_card_of_injOn
        (fun i => if i.1 = a then (if p a j = 0 then b else a) else i.1) (fun i hi => ?_) ?_
      · have hi := (mem_filter.mp (mem_coe.mp hi)).2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        by_cases h1 : i.1 = a
        · simp only [merge, hj, h1, ite_true, ite_false] at hi
          by_cases h2 : p a j = 0
          · simpa [h1, h2] using hi
          · simp [h1, h2]
        · simpa [merge, hj, h1] using hi
      · intro i _ i' _ h
        have hi := i.2
        have hi' := i'.2
        dsimp only at h
        refine Subtype.ext ?_
        split_ifs at h <;> simp_all
    rw [e]
    refine (hp.col j).trans ?_
    unfold cap
    split_ifs <;> first | omega | norm_num

theorem bound_aux (n : ℕ) : ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → J → ℝ),
    Fintype.card ι = n → Valid p → Bound p := by
  induction n with
  | zero => intro ι _ _ p h; exact absurd h Fintype.card_ne_zero
  | succ n ih =>
    intro ι _ _ p hn
    induction hm : size p using Nat.strong_induction_on generalizing p with
    | _ m ihm =>
      intro hp
      subst hm
      by_cases full : ∃ j, arity p j = 2 ∧ ∑ i, p i j = 1
      · obtain ⟨c, h2, h1⟩ := full
        obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2
        have hmem : ∀ i, p i c ≠ 0 ↔ i = a ∨ i = b := fun i => by
          have : i ∈ ({i | p i c ≠ 0} : Finset ι) ↔ i ∈ ({a, b} : Finset ι) := by rw [he]
          simpa using this
        have hz : ∀ i, i ≠ a → i ≠ b → p i c = 0 := fun i h h' => by
          by_contra h3
          exact ((hmem i).mp h3).elim h h'
        have hc : p a c + p b c = 1 := by
          rw [← h1, sum_split hab, sum_eq_zero fun i hi => hz i.1
            (fun h => ne_of_mem_erase hi (Subtype.ext h)) i.2, add_zero]
        have : Nonempty {i // i ≠ b} := ⟨⟨a, hab⟩⟩
        refine bound_merge hp.nonneg hp.row hab
          (lt_of_le_of_ne (hp.nonneg a c) ((hmem a).mpr (Or.inl rfl)).symm)
          (lt_of_le_of_ne (hp.nonneg b c) ((hmem b).mpr (Or.inr rfl)).symm) hc hz
          (ih _ ?_ (merge_valid hp hab hc hz))
        have h3 := Fintype.card_subtype_compl fun i => i = b
        simp only [Fintype.card_subtype_eq] at h3
        change Fintype.card {i // ¬i = b} = n
        omega
      push Not at full
      by_cases pair : ∃ i j l, p i j ≠ 0 ∧ p i l ≠ 0 ∧ ∑ i, p i j < cap p j ∧
          ∑ i, p i l < cap p l ∧ j ≠ l
      · obtain ⟨i, j, l, hj, hl, oj, ol, hjl⟩ := pair
        have pj : 0 < p i j := lt_of_le_of_ne (hp.nonneg i j) hj.symm
        have pl : 0 < p i l := lt_of_le_of_ne (hp.nonneg i l) hl.symm
        let t := min (p i j) (cap p l - ∑ a, p a l)
        let u := min (p i l) (cap p j - ∑ a, p a j)
        have t0 : 0 < t := lt_min pj (sub_pos.mpr ol)
        have u0 : 0 < u := lt_min pl (sub_pos.mpr oj)
        have ht : t = p i j ∨ ∑ a, p a l + t = cap p l := by
          rcases min_choice (p i j) (cap p l - ∑ a, p a l) with h | h
          · exact Or.inl h
          · right; change _ + min _ _ = _; rw [h]; ring
        have hu : u = p i l ∨ ∑ a, p a j + u = cap p j := by
          rcases min_choice (p i l) (cap p j - ∑ a, p a j) with h | h
          · exact Or.inl h
          · right; change _ + min _ _ = _; rw [h]; ring
        have t2 : ∑ a, p a l + t ≤ cap p l := by
          have : t ≤ cap p l - ∑ a, p a l := min_le_right _ _
          linarith
        have u2 : ∑ a, p a j + u ≤ cap p j := by
          have : u ≤ cap p j - ∑ a, p a j := min_le_right _ _
          linarith
        have v1 := shift_valid hp hjl hj hl t0.le (min_le_left _ _) t2
        have v2 := shift_valid hp hjl.symm hl hj u0.le (min_le_left _ _) u2
        have b1 := ihm _ (shift_size hjl hj hl oj ol ht) _ rfl v1
        have b2 := ihm _ (shift_size hjl.symm hl hj ol oj hu) _ rfl v2
        refine bound_mix (i := i) (s := u / (t + u)) (by positivity)
          ((div_lt_one (by positivity)).mpr (by linarith)) hp.nonneg (v1.nonneg i) (v2.nonneg i)
          (fun a ha => Function.update_of_ne ha _ _) (fun a ha => Function.update_of_ne ha _ _)
          (fun c => ?_) b1 b2
        rw [shift, shift, Function.update_self, Function.update_self]
        have : t + u ≠ 0 := by positivity
        split_ifs <;> field_simp <;> ring
      · push Not at pair
        exact bound_terminal hp full pair

/-- **The bound for weighted matchings.** The rows of `p` have sum `1`. Its columns have sum at most
`1`, and at most `3 / 4` if they have three or more entries. Then, for all weights, the weight of
all choices of different columns is at least `2 ^ (1 - k) * ∏ (w / p) ^ p`. -/
theorem bound [Nonempty ι] {p : ι → J → ℝ} (hp : Valid p) : Bound p := bound_aux _ p rfl hp

end WeightedClasses
