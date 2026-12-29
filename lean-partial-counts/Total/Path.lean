import Total.Trace

/-!
# The path of the equality case

Starting from one row in which every label satisfies the equality, `trace` runs through all other rows.
The path returns to the first row: every label has all its conflicts in one row, with mass one.
-/

open Finset Function Neutral
open scoped Classical
namespace Total.Row

variable {R : Type*} {L : R → Type*} [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-! ### Marks -/

lemma mark_le_of (hm : ∀ v, 0 ≤ m v) {S T : Set (Σ r, L r)} {j : R}
    (h : ∀ c, 0 < m ⟨j, c⟩ → (⟨j, c⟩ : Σ r, L r) ∈ S → (⟨j, c⟩ : Σ r, L r) ∈ T) :
    mark S m j ≤ mark T m j := by
  refine sum_le_sum fun c _ ↦ ?_
  by_cases hS : (⟨j, c⟩ : Σ r, L r) ∈ S
  · rcases (hm ⟨j, c⟩).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [ite_eq_left hS, ite_eq_left (h c h0 hS)]
  · rw [ite_eq_right hS]
    split_ifs
    exacts [hm _, le_rfl]

lemma mark_add_compl (S : Set (Σ r, L r)) (j : R) : mark S m j + mark Sᶜ m j = mass m j := by
  rw [mark, mark, mass, ← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hS : (⟨j, c⟩ : Σ r, L r) ∈ S <;> simp [hS]

lemma exists_of_mark (hm : ∀ v, 0 ≤ m v) {S : Set (Σ r, L r)} {j : R} (h : 0 < mark S m j) :
    ∃ c, (⟨j, c⟩ : Σ r, L r) ∈ S ∧ 0 < m ⟨j, c⟩ := by
  by_contra hn
  push Not at hn
  exact h.ne' (mark_zero_of fun c hc ↦ le_antisymm (hn c hc) (hm _))

/-- Two disjoint halves are the whole row. -/
lemma mem_or_of_halves (hm : ∀ v, 0 ≤ m v) {S Z : Set (Σ r, L r)} {j : R} (h2 : mass m j = 2)
    (hS : mark S m j = 1) (hZ : mark Z m j = 1)
    (hd : ∀ c, 0 < m ⟨j, c⟩ → (⟨j, c⟩ : Σ r, L r) ∈ Z → (⟨j, c⟩ : Σ r, L r) ∉ S) (c : L j)
    (hc : 0 < m ⟨j, c⟩) : (⟨j, c⟩ : Σ r, L r) ∈ S ∨ (⟨j, c⟩ : Σ r, L r) ∈ Z := by
  by_contra hn
  push Not at hn
  have e1 := mark_add_compl (m := m) S j
  have e2 := mark_add_compl (m := m) (S ∪ Z) j
  have e3 : mark (S ∪ Z) m j = mark S m j + mark Z m j := by
    rw [mark, mark, mark, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rcases (hm ⟨j, a⟩).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · by_cases hz : (⟨j, a⟩ : Σ r, L r) ∈ Z
      · simp [hz, hd a h0 hz]
      · simp [hz]
  have := mark_eq_zero hm (S := (S ∪ Z)ᶜ) (j := j) (by linarith) c (by simp [hn])
  linarith

lemma nbr_symm {u v : Σ r, L r} (h : u ∈ nbr G v) : v ∈ nbr G u := ⟨h.1.symm, h.2.symm⟩

variable [Fintype R]

lemma mark_nbr_le (h : Partial G m) (v : Σ r, L r) (j : R) : mark (nbr G v) m j ≤ 1 := by
  simpa using load_part_le h {j} v

/-! ### States and dead labels -/

/-- A set of marks with equality in the rows of `A`. -/
structure St (r : ℝ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R)
    (S : Set (Σ r, L r)) : Prop where
  room : room G m A = 1
  marks : ∑ j ∈ A, mark S m j = 1
  eq : Eq1 r G m A S

/-- A half of row `q` without conflicts in the rows of `A`. -/
structure Dead (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R) (q : R)
    (Z : Set (Σ r, L r)) : Prop where
  half : mark Z m q = 1
  dead : ∀ a, (⟨q, a⟩ : Σ r, L r) ∈ Z → 0 < m ⟨q, a⟩ → ∀ w ∈ nbr G ⟨q, a⟩, w.1 ∈ A → m w = 0

lemma Dead.mono {A B : Finset R} {q : R} {Z : Set (Σ r, L r)} (h : Dead G m A q Z) (hB : B ⊆ A) :
    Dead G m B q Z := ⟨h.half, fun a ha h0 w hw hwB ↦ h.dead a ha h0 w hw (hB hwB)⟩

/-- The result of `trace`: the marks lie in row `k`. -/
structure Next (r : ℝ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R)
    (S : Set (Σ r, L r)) (k : R) : Prop where
  mem : k ∈ A
  dead : Dead G m A k S
  other : ∀ j ∈ A, j ≠ k → mark S m j = 0
  next : (A.erase k).Nonempty → ∀ b, (⟨k, b⟩ : Σ r, L r) ∉ S → 0 < m ⟨k, b⟩ →
    St r G m (A.erase k) (nbr G ⟨k, b⟩)

variable {r : ℝ} {A : Finset R} {S : Set (Σ r, L r)}

theorem St.next (hr : Range r) (h : Partial G m) (hm : ∀ j, mass m j = 2) (hS : St r G m A S) :
    ∃ k, Next r G m A S k := by
  obtain ⟨k, hk, h1, h2, h3, h4⟩ := trace hr h (fun j _ ↦ hm j) hS.room hS.marks hS.eq
  exact ⟨k, hk, ⟨h1, fun a ha h0 w hw hwA ↦ h3 _ ha hk h0 w hw hwA⟩, h2, fun hne b hb h0 ↦
    ⟨(h4 hne).1, ((h4 hne).2 b hb h0).1, ((h4 hne).2 b hb h0).2⟩⟩

/-- A label with a state has a conflict. -/
lemma St.alive (hp : ∀ v, 0 ≤ m v) {v : Σ r, L r} (h : St r G m A (nbr G v)) :
    ∃ w ∈ nbr G v, w.1 ∈ A ∧ 0 < m w := by
  by_contra hn
  push Not at hn
  have : ∑ j ∈ A, mark (nbr G v) m j = 0 := sum_eq_zero fun j hj ↦
    mark_zero_of fun c hc ↦ le_antisymm (hn _ hc hj) (hp _)
  rw [h.marks] at this
  exact one_ne_zero this

/-- Dead labels lie among the marks. -/
lemma Next.mem_of_dead (hp : ∀ v, 0 ≤ m v) {k : R} (h : Next r G m A S k)
    (hne : (A.erase k).Nonempty) {c : L k} (hc : 0 < m ⟨k, c⟩)
    (hd : ∀ w ∈ nbr G ⟨k, c⟩, w.1 ∈ A → m w = 0) : (⟨k, c⟩ : Σ r, L r) ∈ S := by
  by_contra hS
  obtain ⟨w, h1, h2, h3⟩ := (h.next hne c hS hc).alive hp
  exact h3.ne' (hd w h1 (mem_of_mem_erase h2))

/-- The path does not enter a dead row before the end. -/
lemma Next.ne_dead (hp : ∀ v, 0 ≤ m v) {k q : R} {Z : Set (Σ r, L r)} (h : Next r G m A S k)
    (hne : (A.erase k).Nonempty) (hZ : Dead G m A q Z)
    (hd : ∀ a, (⟨q, a⟩ : Σ r, L r) ∈ Z → 0 < m ⟨q, a⟩ → (⟨q, a⟩ : Σ r, L r) ∉ S) : k ≠ q := by
  rintro rfl
  obtain ⟨a, ha, h0⟩ := exists_of_mark hp (S := Z) (j := k) (by rw [hZ.half]; exact one_pos)
  exact hd a ha h0 (h.mem_of_dead hp hne h0 (hZ.dead a ha h0))

/-- A label of the row outside the marks. -/
lemma Next.exists_rest (hp : ∀ v, 0 ≤ m v) (hm : ∀ j, mass m j = 2) {k : R}
    (h : Next r G m A S k) : ∃ c, (⟨k, c⟩ : Σ r, L r) ∉ S ∧ 0 < m ⟨k, c⟩ := by
  have := mark_add_compl (m := m) S k
  rw [hm, h.dead.half] at this
  exact exists_of_mark hp (S := Sᶜ) (by linarith)

/-- Conflicts with dead labels have mass zero. -/
lemma Dead.not_mem {q : R} {Z : Set (Σ r, L r)} (hZ : Dead G m A q Z) {v : Σ r, L r}
    (hv : v.1 ∈ A) (h0 : 0 < m v) (a : L q) (ha : (⟨q, a⟩ : Σ r, L r) ∈ Z) (ha0 : 0 < m ⟨q, a⟩) :
    (⟨q, a⟩ : Σ r, L r) ∉ nbr G v := fun h ↦
  h0.ne' (hZ.dead a ha ha0 v (nbr_symm h) hv)

/-- Two rows cannot both be the last one. -/
theorem no_two_dead (hr : Range r) (h : Partial G m) (hm : ∀ j, mass m j = 2) {p q : R}
    (hpq : p ≠ q) {Z Y : Set (Σ r, L r)} : ∀ (n : ℕ) (A : Finset R) (S : Set (Σ r, L r)), #A = n →
    St r G m A S → p ∈ A → q ∈ A → Dead G m A p Z → Dead G m A q Y →
    (∀ a, (⟨p, a⟩ : Σ r, L r) ∈ Z → 0 < m ⟨p, a⟩ → (⟨p, a⟩ : Σ r, L r) ∉ S) →
    (∀ a, (⟨q, a⟩ : Σ r, L r) ∈ Y → 0 < m ⟨q, a⟩ → (⟨q, a⟩ : Σ r, L r) ∉ S) → False := by
  intro n
  induction n with
  | zero => intro A S hA _ hp; simp [card_eq_zero.mp hA] at hp
  | succ n ih =>
    intro A S hA hS hp hq hZ hY h1 h2
    obtain ⟨k, hk⟩ := hS.next hr h hm
    have hne : (A.erase k).Nonempty := by
      by_cases hkp : k = p
      · exact ⟨q, mem_erase.mpr ⟨by rw [hkp]; exact hpq.symm, hq⟩⟩
      · exact ⟨p, mem_erase.mpr ⟨Ne.symm hkp, hp⟩⟩
    have kp := hk.ne_dead h.nonneg hne hZ h1
    have kq := hk.ne_dead h.nonneg hne hY h2
    obtain ⟨c, hc, c0⟩ := hk.exists_rest h.nonneg hm
    exact ih (A.erase k) _ (by rw [card_erase_of_mem hk.mem, hA]; rfl) (hk.next hne c hc c0)
      (mem_erase.mpr ⟨kp.symm, hp⟩) (mem_erase.mpr ⟨kq.symm, hq⟩) (hZ.mono (erase_subset _ _))
      (hY.mono (erase_subset _ _)) (hZ.not_mem hk.mem c0) (hY.not_mem hk.mem c0)

/-- A set of rows closed under conflicts. -/
def Closed (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (X : Set R) : Prop :=
  ∀ u v, u.1 ∈ X → 0 < m u → 0 < m v → v ∈ nbr G u → v.1 ∈ X

/-- A label in conflict with a half of row `j` has mass one of conflicts there. -/
lemma mark_nbr_eq (h : Partial G m) {F : Set (Σ r, L r)} {j : R} (hF : mark F m j = 1)
    {v : Σ r, L r} (hv : ∀ b, (⟨j, b⟩ : Σ r, L r) ∈ F → 0 < m ⟨j, b⟩ → v ∈ nbr G ⟨j, b⟩) :
    mark (nbr G v) m j = 1 :=
  le_antisymm (mark_nbr_le h v j) (hF ▸ mark_le_of h.nonneg fun b h0 hb ↦ nbr_symm (hv b hb h0))

/-- **The path.** The labels of the half `F` of row `k₀` satisfy the equality in the rows of `A`, and the
half `Z` of row `p` has no conflicts in `A` or with `F`. Then all other labels of `A` have all their
conflicts in one row, and all rows are reached. -/
theorem path (hr : Range r) (h : Partial G m) (hm : ∀ j, mass m j = 2) {p : R}
    {Z : Set (Σ r, L r)} : ∀ (n : ℕ) (A : Finset R) (k₀ : R) (F : Set (Σ r, L r)), #A = n →
    mark F m k₀ = 1 →
    (∀ b, (⟨k₀, b⟩ : Σ r, L r) ∈ F → 0 < m ⟨k₀, b⟩ → St r G m A (nbr G ⟨k₀, b⟩)) → p ∈ A →
    Dead G m A p Z → (∀ b, (⟨k₀, b⟩ : Σ r, L r) ∈ F → 0 < m ⟨k₀, b⟩ →
      ∀ a, (⟨p, a⟩ : Σ r, L r) ∈ Z → 0 < m ⟨p, a⟩ → (⟨p, a⟩ : Σ r, L r) ∉ nbr G ⟨k₀, b⟩) →
    (∀ v : Σ r, L r, v.1 ∈ A → 0 < m v → (v.1 = p ∧ v ∈ Z) ∨ ∃ l, mark (nbr G v) m l = 1) ∧
      ∀ X, Closed G m X → k₀ ∈ X → ∀ j ∈ A, j ∈ X := by
  intro n
  induction n with
  | zero => intro A _ _ hA _ _ hp; simp [card_eq_zero.mp hA] at hp
  | succ n ih =>
    intro A k₀ F hA hF hst hp hZ hdis
    obtain ⟨b₀, hb₀, b0⟩ := exists_of_mark h.nonneg (S := F) (j := k₀) (by rw [hF]; exact one_pos)
    obtain ⟨k, hk⟩ := (hst b₀ hb₀ b0).next hr h hm
    obtain ⟨c₀, hc₀, c0⟩ := exists_of_mark h.nonneg (S := nbr G ⟨k₀, b₀⟩) (j := k)
      (by rw [hk.dead.half]; exact one_pos)
    have reach (X : Set R) (hX : Closed G m X) (h0 : k₀ ∈ X) : k ∈ X := hX ⟨k₀, b₀⟩ ⟨k, c₀⟩ h0 b0 c0 hc₀
    rcases (A.erase k).eq_empty_or_nonempty with he | hne
    · -- the last row
      have hAk : A = {k} := by rw [← insert_erase hk.mem, he]; rfl
      subst hAk
      obtain rfl := mem_singleton.mp hp
      refine ⟨?_, fun X hX h0 j hj ↦ mem_singleton.mp hj ▸ reach X hX h0⟩
      rintro ⟨j, c⟩ hj hc
      obtain rfl := mem_singleton.mp hj
      by_cases hcZ : (⟨j, c⟩ : Σ r, L r) ∈ Z
      · exact Or.inl ⟨rfl, hcZ⟩
      refine Or.inr ⟨k₀, mark_nbr_eq h hF fun b hb hb0 ↦ ?_⟩
      have hmk := (hst b hb hb0).marks
      rw [sum_singleton] at hmk
      exact (mem_or_of_halves h.nonneg (hm j) hmk hZ.half
        (fun a ha0 ha ↦ hdis b hb hb0 a ha ha0) c hc).resolve_right hcZ
    have hkp := hk.ne_dead h.nonneg hne hZ (hdis b₀ hb₀ b0)
    obtain ⟨c₁, hc₁, c1⟩ := hk.exists_rest h.nonneg hm
    have hst₁ := hk.next hne c₁ hc₁ c1
    -- all labels of `F` lead to the same row
    have same (b) (hb : (⟨k₀, b⟩ : Σ r, L r) ∈ F) (hb0 : 0 < m ⟨k₀, b⟩) :
        Next r G m A (nbr G ⟨k₀, b⟩) k := by
      obtain ⟨q, hq⟩ := (hst b hb hb0).next hr h hm
      by_cases hqk : q = k
      · exact hqk ▸ hq
      have hqp : q ≠ p := hq.ne_dead h.nonneg ⟨k, mem_erase.mpr ⟨Ne.symm hqk, hk.mem⟩⟩ hZ
        (hdis b hb hb0)
      exact (no_two_dead hr h hm hqp _ (A.erase k) _ rfl hst₁ (mem_erase.mpr ⟨hqk, hq.mem⟩)
        (mem_erase.mpr ⟨hkp.symm, hp⟩) (hq.dead.mono (erase_subset _ _))
        (hZ.mono (erase_subset _ _)) (hq.dead.not_mem hk.mem c1) (hZ.not_mem hk.mem c1)).elim
    have T1 : mark (nbr G ⟨k₀, b₀⟩)ᶜ m k = 1 := by
      have := mark_add_compl (m := m) (nbr G ⟨k₀, b₀⟩) k
      rw [hm, hk.dead.half] at this
      linarith
    obtain ⟨i1, i2⟩ := ih (A.erase k) k (nbr G ⟨k₀, b₀⟩)ᶜ
      (by rw [card_erase_of_mem hk.mem, hA]; rfl) T1 (fun b hb hb0 ↦ hk.next hne b hb hb0)
      (mem_erase.mpr ⟨hkp.symm, hp⟩) (hZ.mono (erase_subset _ _))
      fun b _ hb0 ↦ hZ.not_mem hk.mem hb0
    refine ⟨?_, fun X hX h0 j hj ↦ ?_⟩
    · rintro ⟨j, c⟩ hj hc
      by_cases hjk : j = k
      · subst hjk
        by_cases hcb : (⟨j, c⟩ : Σ r, L r) ∈ nbr G ⟨k₀, b₀⟩
        · refine Or.inr ⟨k₀, mark_nbr_eq h hF fun b hb hb0 ↦ ?_⟩
          exact (same b hb hb0).mem_of_dead h.nonneg hne hc (hk.dead.dead c hcb hc)
        · obtain ⟨l, hl⟩ := (hk.next hne c hcb hc).next hr h hm
          exact Or.inr ⟨l, hl.dead.half⟩
      · exact i1 ⟨j, c⟩ (mem_erase.mpr ⟨hjk, hj⟩) hc
    · by_cases hjk : j = k
      · exact hjk ▸ reach X hX h0
      · exact i2 X hX (reach X hX h0) j (mem_erase.mpr ⟨hjk, hj⟩)

/-- **The cycle.** If all labels of one row satisfy the equality in the other rows, and there are at least
three rows, then every label has conflicts of mass one in one row, and all rows are connected. -/
theorem cycle (hr : Range r) (h : Partial G m) (hm : ∀ j, mass m j = 2)
    (h3 : 3 ≤ Fintype.card R) (i : R)
    (hst : ∀ a, 0 < m ⟨i, a⟩ → St r G m (univ.erase i) (nbr G ⟨i, a⟩)) :
    (∀ v, 0 < m v → ∃ l, mark (nbr G v) m l = 1) ∧
      ∀ X, Closed G m X → i ∈ X → ∀ j, j ∈ X := by
  set A : Finset R := univ.erase i with hA
  have hcA : 2 ≤ #A := by rw [hA, card_erase_of_mem (mem_univ i), card_univ]; omega
  have ne1 {k : R} (hk : k ∈ A) : (A.erase k).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hk]; omega)
  have nx (a : L i) (ha : 0 < m ⟨i, a⟩) := (hst a ha).next hr h hm
  -- the labels leading to row `k`
  let F (k : R) : Set (Σ r, L r) := {v | v.1 = i ∧ 0 < m v ∧ Next r G m A (nbr G v) k}
  have full {k : R} {a : L i} (ha : (⟨i, a⟩ : Σ r, L r) ∈ F k) {c : L k} (hc0 : 0 < m ⟨k, c⟩)
      (hc : (⟨k, c⟩ : Σ r, L r) ∈ nbr G ⟨i, a⟩) {b : L i} (hb : (⟨i, b⟩ : Σ r, L r) ∈ F k) :
      (⟨k, c⟩ : Σ r, L r) ∈ nbr G ⟨i, b⟩ :=
    hb.2.2.mem_of_dead h.nonneg (ne1 hb.2.2.mem) hc0 (ha.2.2.dead.dead c hc hc0)
  have le1 (k : R) : mark (F k) m i ≤ 1 := by
    by_cases hF : ∃ a, (⟨i, a⟩ : Σ r, L r) ∈ F k
    · obtain ⟨a, ha⟩ := hF
      obtain ⟨c, hc, c0⟩ := exists_of_mark h.nonneg (S := nbr G ⟨i, a⟩) (j := k)
        (by rw [ha.2.2.dead.half]; exact one_pos)
      exact (mark_le_of h.nonneg fun b _ hb ↦ nbr_symm (full ha c0 hc hb)).trans
        (mark_nbr_le h ⟨k, c⟩ i)
    · push Not at hF
      rw [mark_zero_of fun c hc ↦ absurd hc (hF c)]
      exact zero_le_one
  obtain ⟨a₀, -, a0⟩ := exists_of_mark h.nonneg (S := Set.univ) (j := i) (by
    have := mark_add_compl (m := m) Set.univ i
    rw [hm, Set.compl_univ, mark_zero_of (S := ∅) (by simp)] at this
    linarith)
  obtain ⟨k, hk⟩ := nx a₀ a0
  obtain ⟨a₁, ha₁, a1⟩ := exists_of_mark h.nonneg (S := (F k)ᶜ) (j := i) (by
    have := mark_add_compl (m := m) (F k) i
    rw [hm] at this
    linarith [le1 k])
  obtain ⟨p, hp⟩ := nx a₁ a1
  have hpk : p ≠ k := by
    rintro rfl
    exact ha₁ ⟨rfl, a1, hp⟩
  obtain ⟨c₁, hc₁, c1⟩ := hk.exists_rest h.nonneg hm
  have two (a : L i) (ha : 0 < m ⟨i, a⟩) :
      (⟨i, a⟩ : Σ r, L r) ∈ F k ∨ (⟨i, a⟩ : Σ r, L r) ∈ F p := by
    obtain ⟨q, hq⟩ := nx a ha
    by_cases hqk : q = k
    · exact Or.inl ⟨rfl, ha, hqk ▸ hq⟩
    by_cases hqp : q = p
    · exact Or.inr ⟨rfl, ha, hqp ▸ hq⟩
    exact (no_two_dead hr h hm hqp _ (A.erase k) _ rfl (hk.next (ne1 hk.mem) c₁ hc₁ c1)
      (mem_erase.mpr ⟨hqk, hq.mem⟩) (mem_erase.mpr ⟨hpk, hp.mem⟩) (hq.dead.mono (erase_subset _ _))
      (hp.dead.mono (erase_subset _ _)) (hq.dead.not_mem hk.mem c1)
      (hp.dead.not_mem hk.mem c1)).elim
  have sum2 : 2 ≤ mark (F k) m i + mark (F p) m i := by
    have e := mark_add_compl (m := m) (F k) i
    rw [hm] at e
    have : mark (F k)ᶜ m i ≤ mark (F p) m i :=
      mark_le_of h.nonneg fun a ha hak ↦ (two a ha).resolve_left hak
    linarith
  have Fk : mark (F k) m i = 1 := le_antisymm (le1 k) (by linarith [le1 p])
  have Fp : mark (F p) m i = 1 := le_antisymm (le1 p) (by linarith [le1 k])
  obtain ⟨g1, g2⟩ := path hr h hm (p := p) (Z := nbr G ⟨i, a₁⟩) _ A i (F k) rfl Fk
    (fun b _ hb0 ↦ hst b hb0) hp.mem hp.dead fun b hb _ a _ ha0 hab ↦
      ha0.ne' (mark_eq_zero h.nonneg (hb.2.2.other p hp.mem hpk) a hab)
  refine ⟨fun v hv ↦ ?_, fun X hX hi j ↦ ?_⟩
  · by_cases hvi : v.1 = i
    · obtain ⟨j, a⟩ := v
      subst hvi
      obtain ⟨q, hq⟩ := nx a hv
      exact ⟨q, hq.dead.half⟩
    · rcases g1 v (mem_erase.mpr ⟨hvi, mem_univ _⟩) hv with ⟨hvp, hvZ⟩ | hl
      · obtain ⟨j, c⟩ := v
        subst hvp
        exact ⟨i, mark_nbr_eq h Fp fun b hb _ ↦ full ⟨rfl, a1, hp⟩ hv hvZ hb⟩
      · exact hl
  · by_cases hji : j = i
    · exact hji ▸ hi
    · exact g2 X hX hi j (mem_erase.mpr ⟨hji, mem_univ _⟩)

end Total.Row
