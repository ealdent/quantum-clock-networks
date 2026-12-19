import Std

/- A rule x → S requires some member of S later than x. Near x U means U
contains a neighbourhood of x. No conditions on metric or dimension. -/
namespace Separation

variable {X : Type}
abbrev SetP (X : Type) := X → Prop
abbrev Rule (X : Type) := X → List X → Prop
abbrev Near (X : Type) := X → SetP X → Prop

def EdgeOpen (N : Near X) (E : Rule X) : Prop :=
  ∀ x S, E x S → ∃ U : SetP X, ∃ W : X → SetP X, N x U ∧
    (∀ s ∈ S, N s (W s)) ∧
    ∀ a, U a → ∀ f : X → X, (∀ s ∈ S, W s (f s)) → E a (S.map f)

def Touch (N : Near X) (A : SetP X) (x : X) : Prop :=
  ∀ U, N x U → ∃ a, U a ∧ A a

def Inside (N : Near X) (A : SetP X) (x : X) : Prop :=
  ∃ U, N x U ∧ ∀ a, U a → A a

def Boundary (N : Near X) (A : SetP X) (x : X) : Prop :=
  Touch N A x ∧ ¬ Inside N A x

def Quiet (E : Rule X) (A : SetP X) : Prop :=
  ∀ x S, E x S → A x → (∀ s ∈ S, A s) → False

def Past (E : Rule X) (A : SetP X) : Prop :=
  ∀ x S, E x S → (∀ s ∈ S, A s) → A x

theorem choose_all {S : List X} (W : X → SetP X) (A : SetP X)
    (h : ∀ s ∈ S, ∃ y, W s y ∧ A y) :
    ∃ f : X → X, ∀ s ∈ S, W s (f s) ∧ A (f s) := by
  classical
  let f := fun s => if hs : s ∈ S then Classical.choose (h s hs) else s
  refine ⟨f, ?_⟩
  intro s hs
  simpa [f, hs] using Classical.choose_spec (h s hs)

variable {N : Near X} {E : Rule X} {A : SetP X}

theorem closure_to_interior (o : EdgeOpen N E) (p : Past E A)
    {x : X} {S : List X} (e : E x S) (h : ∀ s ∈ S, Touch N A s) :
    Inside N A x := by
  obtain ⟨U,W,hu,hw,g⟩ := o x S e
  obtain ⟨f,hf⟩ := choose_all (S := S) W A (fun s hs => h s hs (W s) (hw s hs))
  refine ⟨U,hu,fun a ha => p a (S.map f) (g a ha f (fun s hs => (hf s hs).1)) ?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  exact (hf s hs).2

theorem quiet_boundary (o : EdgeOpen N E) (p : Past E A) :
    Quiet E (Boundary N A) := by
  intro x S e hx hs
  exact hx.2 (closure_to_interior o p e (fun s h => (hs s h).1))

structure Schedule (E : Rule X) where
  le : X → X → Prop
  refl : ∀ a, le a a
  total : ∀ a b, le a b ∨ le b a
  trans : ∀ {a b c}, le a b → le b c → le a c
  respects : ∀ x S, E x S → ∃ s ∈ S, ¬ le s x

variable (r : Schedule E)
def Segment (r : Schedule E) (U : SetP X) (a : X) : Prop :=
  ∃ u, U u ∧ r.le a u

theorem segment_past (U : SetP X) : Past E (Segment r U) := by
  intro a S e h
  obtain ⟨s,hs,hsa⟩ := r.respects a S e
  obtain ⟨u,hu,hsu⟩ := h s hs
  exact ⟨u,hu,r.trans ((r.total a s).resolve_right hsa) hsu⟩

theorem upper (U : SetP X) (base : ∃ u, U u) (S : List X)
    (h : ∀ s ∈ S, Segment r U s) :
    ∃ u, U u ∧ ∀ s ∈ S, r.le s u := by
  induction S with
  | nil =>
    obtain ⟨u,hu⟩ := base
    exact ⟨u,hu,by simp⟩
  | cons a S ih =>
    obtain ⟨u,hu,ha⟩ := h a (by simp)
    obtain ⟨v,hv,hb⟩ := ih (fun s hs => h s (by simp [hs]))
    rcases r.total u v with huv | hvu
    · refine ⟨v,hv,?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨r.trans ha huv,hb⟩
    · refine ⟨u,hu,?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨ha,fun s hs => r.trans (hb s hs) hvu⟩

theorem separate (r : Schedule E) (contains : ∀ x U, N x U → U x)
    (o : EdgeOpen N E) {x : X} {S : List X} (e : E x S) :
    ∃ D : SetP X, Past E D ∧ Quiet E (Boundary N D) ∧
      Inside N D x ∧ ∃ s ∈ S, Inside N (fun z => ¬ D z) s := by
  classical
  obtain ⟨U,W,hu,hw,g⟩ := o x S e
  let D := Segment r U
  refine ⟨D,segment_past r U,quiet_boundary o (segment_past r U),
    ⟨U,hu,fun a ha => ⟨a,ha,r.refl a⟩⟩,?_⟩
  apply Classical.byContradiction
  intro bad
  have meet : ∀ s ∈ S, ∃ y, W s y ∧ D y := by
    intro s hs
    apply Classical.byContradiction
    intro h
    exact bad ⟨s,hs,W s,hw s hs,fun a ha hd => h ⟨a,ha,hd⟩⟩
  obtain ⟨f,hf⟩ := choose_all W D meet
  have members : ∀ z ∈ S.map f, Segment r U z := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    exact (hf s hs).2
  obtain ⟨u,hu',hmax⟩ := upper r U ⟨x,contains x U hu⟩ (S.map f) members
  obtain ⟨s,hs,hbad⟩ := r.respects u _ (g u hu' f (fun s h => (hf s h).1))
  exact hbad (hmax s hs)

/- Abstract dimension step. The external topological input states that a
proper cut of the chosen Cantor manifold has a large frontier. -/
theorem large_quiet (r : Schedule E) (contains : ∀ x U, N x U → U x)
    (o : EdgeOpen N E) (Large : SetP X → Prop)
    (whole : Large (fun _ => True))
    (cut : ∀ D x s, Inside N D x → Inside N (fun z => ¬ D z) s →
      Large (Boundary N D)) :
    ∃ K, Quiet E K ∧ Large K := by
  classical
  by_cases has : ∃ x S, E x S
  · obtain ⟨x,S,e⟩ := has
    obtain ⟨D,_,q,hi,s,_,he⟩ := separate r contains o e
    exact ⟨_,q,cut D x s hi he⟩
  · exact ⟨_,fun x S e _ _ => has ⟨x,S,e⟩,whole⟩

#print axioms choose_all
#print axioms closure_to_interior
#print axioms quiet_boundary
#print axioms segment_past
#print axioms upper
#print axioms separate
#print axioms large_quiet

end Separation
