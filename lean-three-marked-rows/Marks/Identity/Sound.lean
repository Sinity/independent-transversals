import Marks.Identity.Classify

/-! # The search for the types is correct -/

namespace Marks.Identity

/-- Conflicts between ports of different rows, at most one at each port. -/
structure Matching (R : Port → Port → Prop) : Prop where
  symm {x y} : R x y → R y x
  cross {x y} : R x y → x.1 ≠ y.1
  func {x y z} : R x y → R x z → y = z

/-- A renaming of the ports that keeps the rows together. -/
def Rows (g : Port ≃ Port) : Prop := ∀ x y, (g x).1 = (g y).1 ↔ x.1 = y.1

/-- Up to a renaming the conflicts are those of a list in `types`. -/
def HasType (types : List (List ℕ)) (R : Port → Port → Prop) : Prop :=
  ∃ g : Port ≃ Port, Rows g ∧ ∃ t ∈ types, ∀ x y, R (g x) (g y) ↔ adj t x y = true

lemma HasType.of_rename {types : List (List ℕ)} {R : Port → Port → Prop} {g : Port ≃ Port} (hg : Rows g)
    (h : HasType types fun x y ↦ R (g x) (g y)) : HasType types R := by
  obtain ⟨f, hf, t, ht, h⟩ := h
  exact ⟨f.trans g, fun x y ↦ (hg _ _).trans (hf _ _), t, ht, h⟩

lemma Matching.rename {R : Port → Port → Prop} (h : Matching R) {g : Port ≃ Port} (hg : Rows g) :
    Matching fun x y ↦ R (g x) (g y) :=
  ⟨fun e ↦ h.symm e, fun e e' ↦ h.cross e ((hg _ _).mpr e'), fun e f ↦ g.injective (h.func e f)⟩

/-- Any port of a row from `m` on can be moved to row `m`. -/
lemma exists_rename {m : ℕ} (hm : m < 8) (p : Port) (hp : m ≤ p.1.val) (b : Bool) :
    ∃ g : Port ≃ Port, Rows g ∧ g (⟨m, hm⟩, b) = p ∧ (∀ x : Port, x.1.val < m → g x = x) ∧
      ∀ x : Port, m ≤ x.1.val → m ≤ (g x).1.val := by
  let i : Fin 8 := ⟨m, hm⟩
  let e : Fin 8 → Bool ≃ Bool := fun k ↦ if k = i ∧ b ≠ p.2 then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
  refine ⟨Equiv.prodShear (Equiv.swap i p.1) e, fun x y ↦ (Equiv.injective _).eq_iff, ?_, ?_, ?_⟩
  · refine Prod.ext (Equiv.swap_apply_left _ _) ?_
    change e i b = p.2
    by_cases h : b = p.2
    · simp [e, h]
    · have : e i = ⟨not, not, Bool.not_not, Bool.not_not⟩ := ite_eq_left ⟨rfl, h⟩
      rw [this]
      change (!b) = p.2
      revert h; cases b <;> cases p.2 <;> decide
  · intro x hx
    have h1 : x.1 ≠ i := fun h ↦ by rw [h] at hx; exact lt_irrefl _ hx
    have h2 : x.1 ≠ p.1 := fun h ↦ by rw [h] at hx; omega
    refine Prod.ext (Equiv.swap_apply_of_ne_of_ne h1 h2) ?_
    change e x.1 x.2 = x.2
    simp [e, h1]
  · intro x hx
    change m ≤ (Equiv.swap i p.1 x.1).val
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [hp, le_rfl, hx]

/-- The port with number `q`. -/
def port (q : ℕ) (h : q < 16) : Port := (⟨q / 2, by omega⟩, q % 2 == 1)

lemma code_port (q : ℕ) (h : q < 16) : code (port q h) = q := by
  rw [code, port]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h] <;> omega

lemma code_row (x : Port) : code x / 2 = x.1.val := by
  obtain ⟨i, b⟩ := x; cases b <;> simp [code] <;> omega

lemma getD_lt {l : List ℕ} {i d : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, h]

lemma getD_ge {l : List ℕ} {i d : ℕ} (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, h]

/-- What is known about the conflicts. -/
structure Known (u m : ℕ) (M : List ℕ) (R : Port → Port → Prop) : Prop where
  len : M.length = 16
  new (p : Port) : m ≤ p.1.val → M.getD (code p) 17 = 17
  val (p : Port) : M.getD (code p) 17 = 17 ∨ (M.getD (code p) 17 = 16 ∧ ∀ q, ¬ R p q) ∨
    ∃ q : Port, q.1.val < m ∧ M.getD (code p) 17 = code q ∧ R p q
  mate (p : Port) : u ≤ p.1.val → ∃ q, R p q
  um : u ≤ m ∨ 8 ≤ u

section
variable {u m : ℕ} {M : List ℕ} {R : Port → Port → Prop}

lemma getD_set (h : M.length = 16) (p q : Port) (v : ℕ) :
    (M.set (code p) v).getD (code q) 17 = if p = q then v else M.getD (code q) 17 := by
  have := code_lt q
  by_cases e : p = q
  · subst e
    rw [ite_eq_left rfl, getD_lt (by simpa [h]), List.getElem_set_self]
  · have hc : code p ≠ code q := fun h ↦ e (code_inj h)
    rw [ite_eq_right e, getD_lt (by simpa [h]), getD_lt (by omega),
      List.getElem_set_ne hc]

lemma Known.rename (h : Known u m M R) {g : Port ≃ Port} (h1 : ∀ x : Port, x.1.val < m → g x = x)
    (h2 : ∀ x : Port, m ≤ x.1.val → m ≤ (g x).1.val) : Known u m M fun x y ↦ R (g x) (g y) where
  len := h.len
  new := h.new
  val p := by
    by_cases hp : p.1.val < m
    · rcases h.val p with h3 | ⟨h3, h4⟩ | ⟨q, hq, h3, h4⟩
      · exact .inl h3
      · exact .inr (.inl ⟨h3, fun q ↦ by rw [h1 p hp]; exact h4 _⟩)
      · exact .inr (.inr ⟨q, hq, h3, by rw [h1 p hp, h1 q hq]; exact h4⟩)
    · exact .inl (h.new p (not_lt.mp hp))
  mate p hp := by
    have : u ≤ (g p).1.val := by
      by_cases hp' : p.1.val < m
      · rwa [h1 p hp']
      · rcases h.um with h3 | h3
        · exact h3.trans (h2 p (not_lt.mp hp'))
        · have := p.1.isLt; omega
    obtain ⟨q, hq⟩ := h.mate _ this
    exact ⟨g.symm q, by rwa [g.apply_symm_apply]⟩
  um := h.um

/-- No conflict at `q`. -/
lemma Known.none (h : Known u m M R) {q : Port} (hq : q.1.val < m) (hR : ∀ y, ¬ R q y) :
    Known u m (M.set (code q) 16) R where
  len := by simpa using h.len
  new p hp := by
    rw [getD_set h.len, ite_eq_right fun e ↦ by rw [e] at hq; omega]
    exact h.new p hp
  val p := by
    rw [getD_set h.len]
    split_ifs with e
    · subst e; exact .inr (.inl ⟨rfl, hR⟩)
    · exact h.val p
  mate := h.mate
  um := h.um

/-- A conflict between `p` and `q`. -/
lemma Known.link (h : Known u m M R) (hs : Matching R) {p q : Port} (hp : p.1.val < m)
    (hq : q.1.val < m) (hR : R q p) : Known u m ((M.set (code q) (code p)).set (code p) (code q)) R where
  len := by simpa using h.len
  new x hx := by
    rw [getD_set (by simpa using h.len), getD_set h.len, ite_eq_right fun e ↦ by rw [e] at hp; omega,
      ite_eq_right fun e ↦ by rw [e] at hq; omega]
    exact h.new x hx
  val x := by
    rw [getD_set (by simpa using h.len), getD_set h.len]
    split_ifs with e e'
    · subst e; exact .inr (.inr ⟨q, hq, rfl, hs.symm hR⟩)
    · subst e'; exact .inr (.inr ⟨p, hp, rfl, hR⟩)
    · exact h.val x
  mate := h.mate
  um := h.um

/-- One more row. -/
lemma Known.row (h : Known u m M R) (hum : u ≤ m + 1 ∨ 8 ≤ u) : Known u (m + 1) M R where
  len := h.len
  new p hp := h.new p (by omega)
  val p := (h.val p).imp_right (Or.imp_right fun ⟨q, hq, h1⟩ ↦ ⟨q, by omega, h1⟩)
  mate := h.mate
  um := hum

lemma eval_eq (M : List ℕ) (f : List ℕ → Bool) : eval M f = f M := by
  have h (n : ℕ) (f : ℕ → Bool) : forceB n f = f n := by cases n <;> rfl
  induction M generalizing f with
  | nil => rfl
  | cons a l ih => rw [eval, h, ih]

lemma forceB_eq (n : ℕ) (f : ℕ → Bool) : forceB n f = f n := by cases n <;> rfl

lemma leaf_sound {types : List (List ℕ)}
    (hT : ∀ t ∈ types, ∀ x : Port, t.getD (code x) 17 ≠ 17) (h : Known u 8 M R) (hs : Matching R)
    (hl : leaf types M = true) : HasType types R := by
  rw [leaf, Bool.and_eq_true] at hl
  obtain ⟨h1, h2⟩ := hl
  set o := order M
  set o' := inverse o
  have h1 (i : Fin 8) := List.all_eq_true.mp h1 i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
  let e : Fin 8 ≃ Fin 8 :=
    { toFun i := ⟨o.getD i 8, (h1 i).1.1.1⟩
      invFun i := ⟨o'.getD i 8, (h1 i).1.1.2⟩
      left_inv i := Fin.ext (h1 i).1.2
      right_inv i := Fin.ext (h1 i).2 }
  let g : Port ≃ Port := Equiv.prodCongr e (Equiv.refl _)
  have h8 (l : List ℕ) (i : ℕ) (h : l.getD i 8 < 8) : l.getD i 0 = l.getD i 8 := by
    by_cases hi : i < l.length
    · rw [getD_lt hi, getD_lt hi]
    · rw [getD_ge (not_lt.mp hi)] at h
      exact absurd h (lt_irrefl _)
  have hg (x : Port) : code (g x) = 2 * o.getD (code x / 2) 0 + code x % 2 := by
    rw [code_row, h8 _ _ (h1 x.1).1.1.1]
    obtain ⟨i, b⟩ := x
    cases b <;> simp [code, g, e]
  refine ⟨g, fun x y ↦ e.injective.eq_iff, rename o o' M, by simpa using h2, fun x y ↦ ?_⟩
  have ha : (rename o o' M).getD (code x) 17 =
      if M.getD (code (g x)) 17 < 16 then
        2 * o'.getD (M.getD (code (g x)) 17 / 2) 0 + M.getD (code (g x)) 17 % 2
      else M.getD (code (g x)) 17 := by
    have := code_lt x
    rw [rename, getD_lt (by simpa), List.getElem_map, List.getElem_range, hg]
  have hmem : rename o o' M ∈ types := by simpa using h2
  have h17 := hT _ hmem x
  rw [adj, ha, beq_iff_eq]
  rw [ha] at h17
  have hy := code_lt y
  rcases h.val (g x) with h3 | ⟨h3, h4⟩ | ⟨z, -, h3, h4⟩
  · rw [h3] at h17; simp at h17
  · rw [h3]
    simp only [lt_self_iff_false, ite_false]
    exact ⟨fun e ↦ absurd e (h4 _), fun e ↦ by omega⟩
  · obtain ⟨w, rfl⟩ := g.surjective z
    have h5 : 2 * o'.getD (code (g w) / 2) 0 + code (g w) % 2 = code w := by
      rw [code_row, h8 _ _ (h1 _).1.1.2]
      have h6 : o'.getD (g w).1.val 8 = w.1.val := (h1 w.1).1.2
      rw [h6]
      obtain ⟨i, b⟩ := w
      cases b <;> simp [code, g]
    rw [h3, ite_eq_left (code_lt _), h5, code_inj.eq_iff]
    exact ⟨fun e ↦ g.injective (hs.func h4 e), fun e ↦ e ▸ h4⟩

theorem search_sound {types : List (List ℕ)}
    (hT : ∀ t ∈ types, ∀ x : Port, t.getD (code x) 17 ≠ 17) (n : ℕ) {u m : ℕ} {M : List ℕ} {R : Port → Port → Prop}
    (h : Known u m M R) (hs : Matching R) (hm : m ≤ 8) (hc : search types n u m M = true) :
    HasType types R := by
  induction n generalizing u m M R with
  | zero => cases hc
  | succ n ih =>
    rw [search, eval_eq, forceB_eq] at hc
    generalize next m M = q at hc
    split_ifs at hc with h1 h2 h3
    · rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have hq16 : q < 16 := by omega
      obtain ⟨x, rfl⟩ : ∃ x : Port, code x = q := ⟨port q hq16, code_port q hq16⟩
      have hx : x.1.val < m := by rw [← code_row]; omega
      by_cases hR : ∃ y, R x y
      · obtain ⟨y, hy⟩ := hR
        by_cases hym : y.1.val < m
        · have c := List.all_eq_true.mp c2 (code y) (List.mem_range.mpr (by
            have := code_row y; omega))
          rw [Bool.or_eq_true, Nat.beq_eq, code_row, code_row] at c
          have c := c.resolve_left fun e ↦ hs.cross hy (Fin.ext e.symm)
          split_ifs at c with h4
          · exact ih (h.link hs hym hx hy) hs hm c
          · exfalso
            rcases h.val y with h5 | ⟨-, h5⟩ | ⟨z, -, h5, h6⟩
            · exact h4 h5
            · exact h5 x (hs.symm hy)
            · rw [h5, hs.func h6 (hs.symm hy)] at c
              simp at c
        · have hy8 := y.1.isLt
          have c := (Bool.or_eq_true _ _ ▸ c3).resolve_left fun e ↦ by
            have := Nat.ble_eq.mp e
            omega
          have hm8 : m < 8 := by omega
          obtain ⟨g, hg, g1, g2, g3⟩ := exists_rename hm8 y (not_lt.mp hym) (!x.2)
          have hcode : 2 * m + (1 - code x % 2) = code (⟨m, hm8⟩, !x.2) := by
            obtain ⟨i, b⟩ := x
            cases b <;> simp [code]
          rw [hcode] at c
          refine HasType.of_rename hg (ih ?_ (hs.rename hg) (by omega) c)
          refine Known.link ((h.rename g2 g3).row ?_) (hs.rename hg) (by simp) (by omega) ?_
          · rcases h.um with h | h
            exacts [.inl (by omega), .inr h]
          · rw [g1, g2 x hx]; exact hy
      · push Not at hR
        have c := (Bool.or_eq_true _ _ ▸ c1).resolve_left fun e ↦ by
          have h4 := Nat.ble_eq.mp e
          rw [code_row] at h4
          obtain ⟨y, hy⟩ := h.mate x h4
          exact hR y hy
        exact ih (h.none hx hR) hs hm c
    · refine ih (h.row ?_) hs h2 hc
      rcases h.um with h | h
      exacts [.inl (by omega), .inr h]
    · rw [Bool.and_eq_true] at hc
      have hu : 8 ≤ u := not_lt.mp h3
      by_cases hR : ∃ y : Port, m ≤ y.1.val ∧ ∀ z, ¬ R y z
      · obtain ⟨y, hym, hy⟩ := hR
        obtain ⟨g, hg, g1, g2, g3⟩ := exists_rename h2 y hym false
        refine HasType.of_rename hg (ih ?_ (hs.rename hg) h2 hc.1)
        refine Known.none (q := (⟨m, h2⟩, false)) ((h.rename g2 g3).row (.inr hu)) (by simp) fun z ↦ ?_
        rw [g1]; exact hy _
      · push Not at hR
        exact ih ⟨h.len, h.new, h.val, hR, .inl le_rfl⟩ hs hm hc.2
    · obtain rfl : m = 8 := by omega
      exact leaf_sound hT h hs hc

theorem search_ok : search allTypes 40 8 0 (List.replicate 16 17) = true := by decide +kernel

lemma allTypes_known : ∀ t ∈ allTypes, ∀ x : Port, t.getD (code x) 17 ≠ 17 := by decide +kernel

/-- **Classification.** Every matching of ports has one of the 75 types. -/
theorem classify {R : Port → Port → Prop} (hs : Matching R) : HasType allTypes R := by
  refine search_sound allTypes_known 40 ⟨by simp, fun p _ ↦ ?_, fun p ↦ .inl ?_, fun p hp ↦ ?_, .inr le_rfl⟩ hs
    (by norm_num) search_ok
  · have := code_lt p
    rw [getD_lt (by simpa), List.getElem_replicate]
  · have := code_lt p
    rw [getD_lt (by simpa), List.getElem_replicate]
  · have := p.1.isLt; omega

end
end Marks.Identity
