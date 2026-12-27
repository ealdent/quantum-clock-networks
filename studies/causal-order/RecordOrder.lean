import Init

/-!
The order of oriented records.

A configuration is a predicate listing the events marked as having occurred.
S is the family of configurations in the support. No clocks, paths or
Hamiltonians occur in the hypotheses. All closure properties include empty
families. The results concern logical necessity in this support. They do
not identify causal influence without further physical assumptions.
-/

namespace RecordOrder

universe u
abbrev Config (E : Type u) := E → Prop
abbrev Family (E : Type u) := Config E → Prop

variable {E : Type u} {S : Family E} {a b : E} {X : Config E}

/-- Every supported record marking b also marks a. -/
def Before (S : Family E) (a b : E) : Prop :=
  ∀ X, S X → X b → X a

def Separated (S : Family E) : Prop :=
  ∀ a b, (∀ X, S X → (X a ↔ X b)) → a = b

def Binary (S : Family E) : Prop :=
  ∀ X, S X → ∀ a, X a ∨ ¬ X a

def Down (R : E → E → Prop) (X : Config E) : Prop :=
  ∀ ⦃i j⦄, R i j → X j → X i

/-- Every logical downset occurs, including all pointwise copies. -/
def Complete (S : Family E) : Prop :=
  ∀ X, Down (Before S) X → S X

theorem before_refl (S : Family E) (a : E) : Before S a a :=
  fun _ _ h => h

theorem before_trans {c : E} (ab : Before S a b) (bc : Before S b c) :
    Before S a c :=
  fun _ h t => ab _ h (bc _ h t)

theorem separated_iff_antisymm :
    Separated S ↔ (∀ a b, Before S a b → Before S b a → a = b) :=
  ⟨fun h i j ij ji => h i j fun X x => ⟨ji X x, ij X x⟩,
   fun h i j p => h i j (fun X x => (p X x).mpr) (fun X x => (p X x).mp)⟩

theorem supported_down (s : S X) : Down (Before S) X :=
  fun _ _ ij j => ij _ s j

theorem exact_iff (c : Complete S) (X : Config E) :
    S X ↔ Down (Before S) X :=
  ⟨supported_down, c X⟩

/-- Any preorder that generates exactly this family is recovered pointwise. -/
theorem recover {R : E → E → Prop}
    (refl : ∀ i, R i i)
    (trans : ∀ ⦃i j k⦄, R i j → R j k → R i k)
    (model : ∀ X, S X ↔ Down R X) : Before S a b ↔ R a b := by
  constructor
  · intro h
    exact h (fun i => R i b) ((model _).mpr (fun _ _ ij jb => trans ij jb)) (refl b)
  · exact fun ab Y y yb => (model Y).mp y ab yb

/-! Pointwise closure avoids needing an axiom of predicate extensionality. -/

def InterClosed (S : Family E) : Prop :=
  ∀ (F : Family E), (∀ Y, F Y → S Y) →
    ∀ X : Config E, (∀ i, X i ↔ ∀ Y, F Y → Y i) → S X

def UnionClosed (S : Family E) : Prop :=
  ∀ (F : Family E), (∀ Y, F Y → S Y) →
    ∀ X : Config E, (∀ i, X i ↔ ∃ Y, F Y ∧ Y i) → S X

def Past (S : Family E) (a : E) : Config E := fun i => Before S i a

theorem principal_supported (h : InterClosed S) (a : E) : S (Past S a) := by
  refine h (fun Y => S Y ∧ Y a) (fun _ y => y.1) _ ?_
  intro i
  exact ⟨fun p Y y => p Y y.1 y.2, fun p Y y t => p Y ⟨y, t⟩⟩

theorem complete_iff_closed : Complete S ↔ InterClosed S ∧ UnionClosed S := by
  constructor
  · intro c
    constructor
    · intro F sub Y inter
      apply c
      intro i j ij yj
      exact (inter i).mpr fun Z z => ij _ (sub Z z) ((inter j).mp yj Z z)
    · intro F sub Y un
      apply c
      intro i j ij yj
      obtain ⟨Z, z, zj⟩ := (un j).mp yj
      exact (un i).mpr ⟨Z, z, ij _ (sub Z z) zj⟩
  · rintro ⟨meets, joins⟩ Y down
    refine joins (fun Z => ∃ j, Y j ∧ Z = Past S j) ?_ Y ?_
    · rintro _ ⟨j, _, rfl⟩
      exact principal_supported meets j
    · intro i
      constructor
      · exact fun yi => ⟨Past S i, ⟨i, yi, rfl⟩, before_refl S i⟩
      · rintro ⟨_, ⟨j, yj, rfl⟩, ij⟩
        exact down ij yj

/-! Local tests using a single additional mark. -/

def Add (X : Config E) (a : E) : Config E := fun i => X i ∨ i = a

def Ready (S : Family E) (X : Config E) (a : E) : Prop :=
  ∀ i, Before S i a → i ≠ a → X i

theorem insertion_iff [DecidableEq E] (c : Complete S) (s : S X) :
    S (Add X a) ↔ Ready S X a := by
  constructor
  · intro h i ia ne
    exact (ia _ h (Or.inr rfl)).resolve_right ne
  · intro h
    apply c
    intro i j ij mark
    rcases mark with xj | rfl
    · exact Or.inl (ij _ s xj)
    · by_cases e : i = j
      · exact Or.inr e
      · exact Or.inl (h i ij e)

/-- A Hasse cover contains no intervening distinct event. -/
def Cover (S : Family E) (a b : E) : Prop :=
  Before S a b ∧ a ≠ b ∧
    ∀ i, Before S a i → Before S i b → i ≠ a → i ≠ b → False

/-- Only the corner with b present and a absent is forbidden. -/
def ThreeCorners (S : Family E) (a b : E) : Prop :=
  a ≠ b ∧ ∃ X : Config E, S X ∧ ¬ X a ∧ ¬ X b ∧
    S (Add X a) ∧ S (Add (Add X a) b) ∧ ¬ S (Add X b)

/-- Every corner is supported, holding all other flags fixed. -/
def FourCorners (S : Family E) (a b : E) : Prop :=
  a ≠ b ∧ ∃ X : Config E, S X ∧ ¬ X a ∧ ¬ X b ∧
    S (Add X a) ∧ S (Add (Add X a) b) ∧ S (Add X b)

theorem cover_iff_three [DecidableEq E]
    (c : Complete S) (sep : Separated S) (dec : Binary S) :
    Cover S a b ↔ ThreeCorners S a b := by
  constructor
  · rintro ⟨ab, ne, direct⟩
    let Y : Config E := fun i => Before S i b ∧ i ≠ a ∧ i ≠ b
    have y : S Y := by
      apply c
      intro i j ij mark
      refine ⟨before_trans ij mark.1, ?_, ?_⟩
      · intro eq
        subst i
        exact direct j ij mark.1 mark.2.1 mark.2.2
      · intro eq
        subst i
        exact mark.2.2 (separated_iff_antisymm.mp sep j b mark.1 ij)
    have ya : S (Add Y a) := by
      apply (insertion_iff c y).mpr
      intro i ia nia
      refine ⟨before_trans ia ab, nia, ?_⟩
      intro eq
      subst i
      exact ne (separated_iff_antisymm.mp sep a b ab ia)
    have yab : S (Add (Add Y a) b) := by
      apply (insertion_iff c ya).mpr
      intro i ib nib
      by_cases e : i = a
      · exact Or.inr e
      · exact Or.inl ⟨ib, e, nib⟩
    refine ⟨ne, Y, y, (fun t => t.2.1 rfl), (fun t => t.2.2 rfl), ya, yab, ?_⟩
    intro yb
    exact ((ab _ yb (Or.inr rfl)).resolve_right ne).2.1 rfl
  · rintro ⟨ne, Y, y, noA, _, ya, both, miss⟩
    have ready : Ready S (Add Y a) b := (insertion_iff c ya).mp both
    constructor
    · intro Z z zb
      rcases dec Z z a with za | nza
      · exact za
      · exfalso
        apply miss
        apply (insertion_iff c y).mpr
        intro i ib nib
        rcases ready i ib nib with yi | eq
        · exact yi
        · subst i
          exact False.elim (nza (ib _ z zb))
    · exact ⟨ne, fun i ai ib nia nib => noA (ai _ y ((ready i ib nib).resolve_right nia))⟩

theorem incomparable_iff_four [DecidableEq E]
    (c : Complete S) (sep : Separated S) :
    (¬ Before S a b ∧ ¬ Before S b a) ↔ FourCorners S a b := by
  constructor
  · rintro ⟨nab, nba⟩
    let Y : Config E := fun i => (Before S i a ∨ Before S i b) ∧ i ≠ a ∧ i ≠ b
    have y : S Y := by
      apply c
      intro i j ij mark
      rcases mark with ⟨ja | jb, nja, njb⟩
      · refine ⟨Or.inl (before_trans ij ja), ?_, ?_⟩
        · intro eq
          subst i
          exact nja (separated_iff_antisymm.mp sep j a ja ij)
        · intro eq
          subst i
          exact nba (before_trans ij ja)
      · refine ⟨Or.inr (before_trans ij jb), ?_, ?_⟩
        · intro eq
          subst i
          exact nab (before_trans ij jb)
        · intro eq
          subst i
          exact njb (separated_iff_antisymm.mp sep j b jb ij)
    have ya : S (Add Y a) := by
      apply (insertion_iff c y).mpr
      intro i ia nia
      refine ⟨Or.inl ia, nia, ?_⟩
      intro eq
      subst i
      exact nba ia
    have ready : Ready S Y b := by
      intro i ib nib
      refine ⟨Or.inr ib, ?_, nib⟩
      intro eq
      subst i
      exact nab ib
    have yab : S (Add (Add Y a) b) :=
      (insertion_iff c ya).mpr fun i ib nib => Or.inl (ready i ib nib)
    have ne : a ≠ b := by
      intro eq
      subst b
      exact nab (before_refl S a)
    exact ⟨ne, Y, y, (fun t => t.2.1 rfl), (fun t => t.2.2 rfl), ya, yab,
      (insertion_iff c y).mpr ready⟩
  · rintro ⟨ne, Y, _, noA, noB, ya, _, yb⟩
    exact ⟨fun ab => noA ((ab _ yb (Or.inr rfl)).resolve_right ne),
      fun ba => noB ((ba _ ya (Or.inr rfl)).resolve_right (Ne.symm ne))⟩

/-! Globally reversing the convention for an occurred event. -/

def Reverse (S : Family E) : Family E :=
  fun X => ∃ Y, S Y ∧ ∀ i, X i ↔ ¬ Y i

theorem reverse_iff (dec : Binary S) :
    Before (Reverse S) a b ↔ Before S b a := by
  constructor
  · intro ab Y y ya
    rcases dec Y y b with yb | nyb
    · exact yb
    · exact False.elim (ab (fun i => ¬ Y i) ⟨Y, y, fun _ => Iff.rfl⟩ nyb ya)
  · rintro ba X ⟨Y, y, rev⟩ xb
    exact (rev a).mpr fun ya => (rev b).mp xb (ba _ y ya)

theorem symmetric_no_arrow (dec : Binary S) (sep : Separated S)
    (sym : ∀ X, S X ↔ Reverse S X)
    (ab : Before S a b) : a = b := by
  have rev : Before (Reverse S) a b := fun X x => ab X ((sym X).mpr x)
  exact separated_iff_antisymm.mp sep a b ab ((reverse_iff dec).mp rev)

#print axioms before_refl
#print axioms before_trans
#print axioms separated_iff_antisymm
#print axioms supported_down
#print axioms exact_iff
#print axioms recover
#print axioms principal_supported
#print axioms complete_iff_closed
#print axioms insertion_iff
#print axioms cover_iff_three
#print axioms incomparable_iff_four
#print axioms reverse_iff
#print axioms symmetric_no_arrow

end RecordOrder
