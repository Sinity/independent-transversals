module

public import FewRows.Eight.PatternChecker

/-!
Run independent chunks on blank tables. The combined result is the pointwise
sum of packed naturals. This lemma is about the actual checker, before any
interpretation of its digits. Bounds on carries are still needed for soundness.
-/

@[expose] public section

namespace FewRows

namespace Chunks

abbrev T := Table Nat

def blank : T → T
  | .leaf _ => .leaf 0
  | .node l r => .node (blank l) (blank r)

def plus : T → T → T
  | .leaf a, .leaf b => .leaf (Nat.add a b)
  | .node l r, .node x y => .node (plus l x) (plus r y)
  | t, _ => t

theorem eq_of_test {a b : T} (h : a.eqb b = true) : a = b := by
  induction a generalizing b with
  | leaf a =>
    cases b with
    | leaf b => exact congrArg Table.leaf (Nat.eq_of_beq_eq_true h)
    | node => cases h
  | node l r hl hr =>
    cases b with
    | leaf => cases h
    | node x y =>
      have h' : l.eqb x = true ∧ r.eqb y = true := Bool.and_eq_true_iff.mp h
      rw [hl h'.1, hr h'.2]

theorem result {a : Option T} {b : T} (h : b.isResult a = true) : a = some b := by
  cases a with
  | none => cases h
  | some a => exact congrArg some (eq_of_test h)

private def Stable (f : T → Option T) : Prop :=
  ∀ {a t}, f a = some t → blank t = blank a ∧ ∀ b, f (plus a b) = some (plus t b)

private theorem pureStable : Stable some := by
  intro a t h
  cases h
  exact ⟨rfl, fun _ => rfl⟩

private theorem thenStable {f g : T → Option T} (hf : Stable f) (hg : Stable g) :
    Stable (fun a => andThen (f a) g) := by
  intro a t h
  dsimp only at h ⊢
  cases he : f a with
  | none => rw [he] at h; cases h
  | some x =>
    rw [he] at h
    change g x = some t at h
    obtain ⟨e, hs⟩ := hf he
    obtain ⟨d, ht⟩ := hg h
    exact ⟨d.trans e, fun b => by rw [hs b]; exact ht b⟩

private theorem ifStable {c : Bool} {f g : T → Option T} (hf : Stable f) (hg : Stable g) :
    Stable (fun a => cond c (f a) (g a)) := by
  cases c
  · exact hg
  · exact hf

private theorem failStable : Stable (fun _ => none) := by
  intro a t h
  cases h

private theorem putStable (W B : Nat) (R : T) (i key v : Nat) :
    Stable (fun a => put W B R a i key v) := by
  induction R generalizing i with
  | leaf R =>
    intro a t h
    dsimp only at h ⊢
    cases a with
    | node => cases h
    | leaf a =>
      have lo (x : Nat) : Nat.ble (Nat.mod x 2) 1 = true :=
        Nat.ble_eq.mpr (Nat.le_of_lt_succ (Nat.mod_lt x (by decide)))
      cases he : (Nat.beq (Nat.mod (Nat.shiftRight R (Nat.mul 96 i)) (2 ^ 96)) key &&
          Nat.ble (Nat.succ i) (2 ^ W)) <;>
        simp only [put, lo, Bool.and_true, he, Bool.cond_true, Bool.cond_false] at h
      · cases h
      · cases h
        refine ⟨rfl, fun b => ?_⟩
        cases b <;> simp only [put, plus, lo, Bool.and_true, he, Bool.cond_true]
        exact congrArg (some ∘ Table.leaf) (Nat.add_right_comm _ _ _)
  | node l r hl hr =>
    intro a t h
    dsimp only at h ⊢
    cases a with
    | leaf => cases h
    | node a d =>
      rw [put] at h
      cases c : Nat.beq (Nat.mod i 2) 0 <;> rw [c] at h
      · cases e : put W B r d (Nat.div i 2) key v with
        | none => simp [e] at h
        | some x =>
          obtain ⟨b, f⟩ := hr _ e
          simp [e] at h
          subst t
          refine ⟨by simp [blank, b], fun z => ?_⟩
          cases z <;> simp [put, plus, c, e, f]
      · cases e : put W B l a (Nat.div i 2) key v with
        | none => simp [e] at h
        | some x =>
          obtain ⟨b, f⟩ := hl _ e
          simp [e] at h
          subst t
          refine ⟨by simp [blank, b], fun z => ?_⟩
          cases z <;> simp [put, plus, c, e, f]

variable (F : Format) (P : Table Relabel) (R : T) (s : Nat)

private theorem expandStable (src m w j d : Nat) (L : List Label)
    (e : Nat) (E : List Nat) (p q o : Nat) :
    Stable (F.expand P R src m w j d L e E p q o) := by
  induction L generalizing e E p q o with
  | nil =>
    simp only [Format.expand, Format.leaf]
    apply ifStable pureStable
    exact ifStable (putStable _ _ _ _ _ _) failStable
  | cons a l ih =>
    simp only [Format.expand]
    exact ifStable (ih _ _ _ _ _) (thenStable (ih _ _ _ _ _) (ih _ _ _ _ _))

private theorem basesStable (g : Group) (src : Nat) (bs : List Base) (j : Nat) :
    Stable (F.bases P R s g src bs j) := by
  induction bs generalizing j with
  | nil => exact pureStable
  | cons b bs ih =>
    simp only [Format.bases]
    exact thenStable (ifStable (expandStable _ _ _ _ _ _ _ _ _ _ _ _ _ _) pureStable) (ih _)

private theorem runStable (l : List Group) : Stable (F.run P R s l) := by
  induction l with
  | nil => exact pureStable
  | cons g l ih =>
    simp only [Format.run]
    exact thenStable (basesStable _ _ _ _ _ _ _ _) ih

private theorem keysStable (l : List Extra) : Stable (F.addKeys R s l) := by
  induction l with
  | nil => exact pureStable
  | cons x l ih =>
    simp only [Format.addKeys]
    exact thenStable (ifStable (putStable _ _ _ _ _ _) pureStable) ih

private theorem chain {f g : T → Option T} (hf : Stable f) (hg : Stable g)
    {r a b : T} (h : f (blank r) = some a) (k : g (blank r) = some b) :
    g a = some (plus b a) := by
  have ea : blank (blank r) = blank r := by
    clear h k
    induction r with
    | leaf => rfl
    | node l r hl hr => simp [blank, hl, hr]
  have zero : ∀ t, plus (blank t) t = t := by
    intro t
    induction t with
    | leaf x => exact congrArg Table.leaf (Nat.zero_add x)
    | node l r hl hr => simp [blank, plus, hl, hr]
  have z := (hf h).1.trans ea
  have next := (hg k).2 a
  rw [← z, zero] at next
  exact next

private theorem then_bind {α : Type} (x : Option α) (f : α → Option α)
    (g : α → Option α) :
    andThen (andThen x f) g = andThen x (fun y => andThen (f y) g) := by
  cases x <;> rfl

variable {F P R s}

theorem run_append {l r : List Group} {a b : T}
    (h : F.run P R s l (blank R) = some a) (k : F.run P R s r (blank R) = some b) :
    F.run P R s (l ++ r) (blank R) = some (plus b a) := by
  have app (l : List Group) (t : T) :
      F.run P R s (l ++ r) t = andThen (F.run P R s l t) (F.run P R s r) := by
    induction l generalizing t with
    | nil => rfl
    | cons g l ih => simp only [List.cons_append, Format.run]; rw [then_bind, funext ih]
  rw [app, h]
  exact chain (runStable _ _ _ _ _) (runStable _ _ _ _ _) h k

theorem keys_append {l r : List Extra} {a b : T}
    (h : F.addKeys R s l (blank R) = some a) (k : F.addKeys R s r (blank R) = some b) :
    F.addKeys R s (l ++ r) (blank R) = some (plus b a) := by
  have app (l : List Extra) (t : T) :
      F.addKeys R s (l ++ r) t = andThen (F.addKeys R s l t) (F.addKeys R s r) := by
    induction l generalizing t with
    | nil => rfl
    | cons g l ih => simp only [List.cons_append, Format.addKeys]; rw [then_bind, funext ih]
  rw [app, h]
  exact chain (keysStable _ _ _ _) (keysStable _ _ _ _) h k

theorem combine {l : List Extra} {r : List Group} {a b : T}
    (h : F.addKeys R s l (blank R) = some a) (k : F.run P R s r (blank R) = some b) :
    F.run P R s r a = some (plus b a) :=
  chain (keysStable _ _ _ _) (runStable _ _ _ _ _) h k

theorem marked_append (l r : List Group) (t : Nat) :
    markedAll (l ++ r) t = markedAll l t ++ markedAll r (t + l.length) := by
  induction l generalizing t with
  | nil => simp [markedAll]
  | cons g l ih =>
    simp [markedAll, ih, Nat.add_right_comm t 1, Nat.add_assoc]

/-- Test the selectors only, without expanding an unneeded list. -/
def absent (s : Nat) (l : List Group) : Bool :=
  l.all fun g => g.bases.all fun b => !(Nat.beq b.sel s)

theorem skip (F : Format) (P : Table Relabel) (R : T) {l : List Group}
    (h : absent s l = true) (t : T) : F.run P R s l t = some t := by
  have base (g : Group) (bs : List Base)
      (hs : bs.all (fun b => !(Nat.beq b.sel s)) = true) (j : Nat) :
      F.bases P R s g (Format.rowsOf g.labels) bs j t = some t := by
    induction bs generalizing j with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hs
      rw [Format.bases, hs.1, Bool.cond_false]
      exact ih hs.2 _
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [absent, List.all_cons, Bool.and_eq_true] at h
    rw [Format.run, base g _ h.1]
    exact ih h.2

/-- Unpack sparse local lanes. Each word stores a position below 2^W and
a pair of B-bit fields. The equality checks do not trust this encoding. -/
def scatter (W B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | n+1, z, a =>
    scatter W B n (Nat.shiftRight z (Nat.add W (Nat.mul 2 B)))
      (Nat.lor a (Nat.shiftLeft (Nat.mod (Nat.shiftRight z W) (2 ^ (2*B)))
        (Nat.mul (Nat.mul 2 B) (Nat.mod z (2 ^ W)))))

end Chunks

end FewRows
