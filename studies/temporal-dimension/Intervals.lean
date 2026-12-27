import Std

/-!
An interval reading for a family of open response rules.
B is an indexed family of basic neighbourhoods. The rule itself supplies
a witness box in this base. We start from a compatible total preorder.
No compactness, dimension or real analysis lemma is assumed in Lean.

A mass on index sets need only be monotone and increase by at least the
given positive weight when an absent index is added. For a countable base
the convergent positive series is an external instance. The finite list
instance at the end is constructed and proved here, including repetitions.
-/
namespace IntervalClock

variable {X I T : Type}
abbrev Region (X : Type) := X → Prop
abbrev Rule (X : Type) := X → List X → Prop

def Sub (A D : Region I) := ∀ i, A i → D i

structure Schedule (E : Rule X) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  total : ∀ x y, le x y ∨ le y x
  respects : ∀ x S, E x S → ∃ y ∈ S, ¬ le y x

def OpenRules (B : I → Region X) (E : Rule X) : Prop :=
  ∀ x S, E x S → ∃ i : I, ∃ j : X → I, B i x ∧ (∀ y ∈ S, B (j y) y) ∧
    ∀ u, B i u → ∀ f : X → X, (∀ y ∈ S, B (j y) (f y)) → E u (S.map f)

variable {E : Rule X} {B : I → Region X} (r : Schedule E)

def Cut (r : Schedule E) (B : I → Region X) (i : I) (z : X) :=
  ∃ u, B i u ∧ r.le z u

def Inside (B : I → Region X) (D : Region X) (x : X) :=
  ∃ i, B i x ∧ Sub (B i) D

def Touch (B : I → Region X) (D : Region X) (x : X) :=
  ∀ i, B i x → ∃ z, B i z ∧ D z

theorem nested (B : I → Region X) (i k : I) :
    Sub (Cut r B i) (Cut r B k) ∨ Sub (Cut r B k) (Cut r B i) := by
  classical
  by_cases h : Sub (Cut r B i) (Cut r B k)
  · exact .inl h
  right
  intro x hx
  obtain ⟨v,hv,hxv⟩ := hx
  apply Classical.byContradiction
  intro hn
  apply h
  intro y hy
  obtain ⟨u,hu,hyu⟩ := hy
  rcases r.total u v with huv | hvu
  · exact ⟨v,hv,r.trans hyu huv⟩
  · exact False.elim (hn ⟨u,hu,r.trans hxv hvu⟩)

/-- Every finite list in a cut has a common upper bound in its generating box. -/
theorem upper {i : I} {x : X} (hx : B i x) (S : List X)
    (hs : ∀ s ∈ S, Cut r B i s) :
    ∃ u, B i u ∧ ∀ s ∈ S, r.le s u := by
  induction S with
  | nil => exact ⟨x,hx,by simp⟩
  | cons a S ih =>
    obtain ⟨v,hv,hav⟩ := hs a (by simp)
    obtain ⟨u,hu,h⟩ := ih (fun s h => hs s (by simp [h]))
    rcases r.total v u with vu | uv
    · exact ⟨u,hu,List.forall_mem_cons.mpr ⟨r.trans hav vu,h⟩⟩
    · exact ⟨v,hv,List.forall_mem_cons.mpr ⟨hav,fun s hs => r.trans (h s hs) uv⟩⟩

/-- A single receiver box misses the entire cut. -/
theorem boxes (o : OpenRules B E) {x : X} {S : List X} (e : E x S) :
    ∃ i, B i x ∧ ∃ y ∈ S, ∃ k, B k y ∧ ∀ v, B k v → ¬ Cut r B i v := by
  classical
  obtain ⟨i,j,hi,hj,active⟩ := o x S e
  refine ⟨i,hi,?_⟩
  apply Classical.byContradiction
  intro bad
  have meet : ∀ y ∈ S, ∃ z, B (j y) z ∧ Cut r B i z := by
    intro y hy
    apply Classical.byContradiction
    intro h
    exact bad ⟨y,hy,j y,hj y hy,fun z hz hd => h ⟨z,hz,hd⟩⟩
  let f := fun y => if hy : y ∈ S then Classical.choose (meet y hy) else y
  have hf : ∀ y ∈ S, B (j y) (f y) ∧ Cut r B i (f y) := by
    intro y hy
    simpa [f,hy] using Classical.choose_spec (meet y hy)
  have past : ∀ z ∈ S.map f, Cut r B i z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact (hf y hy).2
  obtain ⟨u,hu,top⟩ := upper r hi _ past
  obtain ⟨z,hz,hn⟩ := r.respects _ _ (active u hu f (fun y hy => (hf y hy).1))
  exact hn (top z hz)

def Lo (r : Schedule E) (B : I → Region X) (z : X) : Region I :=
  fun k => ¬ Touch B (Cut r B k) z

def Hi (r : Schedule E) (B : I → Region X) (z : X) : Region I :=
  fun k => ¬ Inside B (Cut r B k) z

theorem noncrossing (B : I → Region X) (z : X) : Sub (Lo r B z) (Hi r B z) := by
  rintro k h ⟨i,hi,sub⟩
  exact h (fun j hj => ⟨z,hj,sub z hi⟩)

/-- On these two boxes, all upper bits at the source are lower bits at the
receiver. One specific extra bit belongs to the receiver throughout. -/
theorem extra_bit {i k : I} {u v : X} (hu : B i u) (hv : B k v)
    (miss : ∀ z, B k z → ¬ Cut r B i z) :
    ¬ Hi r B u i ∧ Sub (fun n => n = i ∨ Hi r B u n) (Lo r B v) := by
  have inBox : Sub (B i) (Cut r B i) := fun z h => ⟨z,h,r.refl z⟩
  constructor
  · exact fun h => h ⟨i,hu,inBox⟩
  intro n hn touch
  obtain ⟨z,hz,cut⟩ := touch k hv
  rcases hn with rfl | h
  · exact miss z hz cut
  rcases nested r B i n with sub | sub
  · exact h ⟨i,hu,fun y hy => sub y (inBox y hy)⟩
  · exact miss z hz (sub z cut)

variable [LE T] [Add T]

structure Mass (I T : Type) [LE T] [Add T] where
  value : Region I → T
  weight : I → T
  mono : ∀ {A D}, Sub A D → value A ≤ value D
  insert : ∀ A i, ¬ A i → value A + weight i ≤ value (fun n => n = i ∨ A n)
  positive : ∀ a i, ¬ a + weight i ≤ a
  refl : ∀ a : T, a ≤ a
  chain : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c

variable (m : Mass I T)

def Reading (r : Schedule E) (B : I → Region X) (m : Mass I T) (z : X) (t : T) :=
  m.value (Lo r B z) ≤ t ∧ t ≤ m.value (Hi r B z)

theorem endpoints (B : I → Region X) (z : X) :
    m.value (Lo r B z) ≤ m.value (Hi r B z) :=
  m.mono (noncrossing r B z)

theorem has_reading (B : I → Region X) (z : X) : ∃ t, Reading r B m z t :=
  ⟨m.value (Lo r B z),m.refl _,endpoints r m B z⟩

/-- The weight of the separating source box is a uniform positive margin. -/
theorem robust_gap (o : OpenRules B E) {x : X} {S : List X} (e : E x S) :
    ∃ i, B i x ∧ ∃ y ∈ S, ∃ k, B k y ∧
      ∀ u, B i u → ∀ v, B k v →
        m.value (Hi r B u) + m.weight i ≤ m.value (Lo r B v) := by
  obtain ⟨i,hx,y,hy,k,hk,miss⟩ := boxes r o e
  refine ⟨i,hx,y,hy,k,hk,?_⟩
  intro u hu v hv
  obtain ⟨off,sub⟩ := extra_bit r hu hv miss
  exact m.chain (m.insert _ i off) (m.mono sub)

/-- The later receiver works simultaneously for all choices of readings. -/
theorem any_readings (o : OpenRules B E) {x : X} {S : List X} (e : E x S) :
    ∃ y ∈ S, ∀ a b, Reading r B m x a → Reading r B m y b → ¬ b ≤ a := by
  obtain ⟨i,hx,y,hy,k,hk,gap⟩ := robust_gap r m o e
  refine ⟨y,hy,?_⟩
  intro a b ha hb h
  exact m.positive _ i (m.chain (gap x hx y hk) (m.chain hb.1 (m.chain h ha.2)))

theorem quiet_slice (o : OpenRules B E) (t : T)
    {x : X} {S : List X} (e : E x S) (hx : Reading r B m x t)
    (hs : ∀ s ∈ S, Reading r B m s t) : False := by
  obtain ⟨y,hy,h⟩ := any_readings r m o e
  exact h t t hx (hs y hy) (m.refl t)

section Finite

noncomputable def tally (w : I → Nat) (A : Region I) : List I → Nat := by
  classical
  exact fun L => (L.map (fun i => if A i then w i else 0)).sum

theorem tally_mono (w : I → Nat) (L : List I) {A D : Region I} (h : Sub A D) :
    tally w A L ≤ tally w D L := by
  classical
  induction L with
  | nil => simp [tally]
  | cons i L ih =>
    have bit : (if A i then w i else 0) ≤ (if D i then w i else 0) := by
      by_cases ha : A i
      · simp [ha,h i ha]
      · simp [ha]
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add bit ih

theorem tally_insert (w : I → Nat) (L : List I) (A : Region I) (i : I)
    (mem : i ∈ L) (off : ¬ A i) :
    tally w A L + w i ≤ tally w (fun n => n = i ∨ A n) L := by
  classical
  let D := fun n => n = i ∨ A n
  induction L with
  | nil => simp at mem
  | cons j L ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · have mono := tally_mono w L (A := A) (D := D) (fun _ h => .inr h)
      simp [tally,off,D] at mono ⊢
      omega
    · have step := ih h
      by_cases ha : A j
      · simp [tally,ha] at step ⊢
        omega
      · by_cases eq : j = i
        · simp [tally,eq,off] at step ⊢
          omega
        · simp [tally,ha,eq] at step ⊢
          omega

noncomputable def finiteMass (L : List I) (cover : ∀ i, i ∈ L)
    (w : I → Nat) (pos : ∀ i, 0 < w i) : Mass I Nat where
  value A := tally w A L
  weight := w
  mono := tally_mono w L
  insert A i off := tally_insert w L A i (cover i) off
  positive a i := by have := pos i; omega
  refl := Nat.le_refl
  chain := Nat.le_trans

end Finite

#print axioms nested
#print axioms upper
#print axioms boxes
#print axioms noncrossing
#print axioms extra_bit
#print axioms endpoints
#print axioms has_reading
#print axioms robust_gap
#print axioms any_readings
#print axioms quiet_slice
#print axioms tally_mono
#print axioms tally_insert
#print axioms finiteMass
end IntervalClock
