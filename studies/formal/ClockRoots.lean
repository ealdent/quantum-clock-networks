import Formal.ClockMoves

/-!
Every product word has a unique result after all possible erasures.
The all-blank component is characterized by the ability to build its
members by activations alone. Later we will compare its energy to every
other component, including those with inactive but referenced sites.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable {f : Policy G B} {D : Finset V} {q x y : Word G B} {i : V}

/-- Even from a nonblank base, any newly written, unreferenced site
can be taken last. Its contents are forced by the other sites. -/
theorem Grow.peel (p : Grow f D q x) (free : q i = none) (on : x i ≠ none)
    (last : ∀ j, slot x j i = none) :
    ∃ t, Grow f D q t ∧ i ∈ D ∧ Move f i t x := by
  induction p with
  | start => exact (on free).elim
  | @add y j r hj a ih =>
    by_cases n : i = j
    · subst j; exact ⟨y,r,hj,a,rfl⟩
    have yi : y i ≠ none := by rwa [write_ne _ _ n] at on
    have independent : ¬G.Adj i j :=
      fun e => ((sees_write _ _ _ _).mpr ⟨e.symm,yi⟩) (last j)
    have ly : ∀ k, slot y k i = none := by
      intro k
      by_cases h : k = j
      · subst k; exact slot_none a.1 _
      rw [← slot_stable f y h,last]
    obtain ⟨t,pt,hi,b,rfl⟩ := ih yi ly
    have tj := ((ready_write f b j).mp a).2
    exact ⟨write f t j,pt.add hj tj,hi,(ready_write _ tj i).mpr ⟨n,b⟩,
      (commute f t n independent).symm⟩

/-- An incoming citation in a fixed row would prevent activation. -/
theorem Grow.not_cited (p : Grow f D q x) (free : q i = none) (on : x i ≠ none) :
    ready q i := by
  induction p with
  | start => exact (on free).elim
  | @add y j r _ a ih =>
    by_cases n : i = j
    · subst j; exact r.ready_base a
    rw [write_ne _ _ n] at on; exact ih on

section Finite
variable [Fintype V]

omit [DecidableEq V] in
section

def active (x : Word G B) : Finset V := univ.filter fun i => x i ≠ none

theorem mem_active : i ∈ active x ↔ x i ≠ none := by simp [active]

theorem inactive : i ∉ active x ↔ x i = none := by simp [mem_active]

theorem active_blank (G : SimpleGraph V) (B : Type) : active (blank G B) = ∅ := by
  ext; simp [mem_active,blank]

end

theorem active_write (x : Word G B) (i : V) (f : Policy G B) :
    active (write f x i) = insert i (active x) := by
  ext j
  by_cases n : j = i
  · subst j; simp [mem_active,written]
  simp [mem_active,n,write_ne _ _ n]

theorem Move.size (m : Move f i x y) : (active y).card = (active x).card + 1 := by
  rw [← m.2,active_write,card_insert_of_notMem (inactive.mpr m.1.1)]

theorem Grow.active_sub (p : Grow f D q x) : active q ⊆ active x := by
  intro j a
  rw [mem_active,p.fixes (mem_active.mp a)]
  exact mem_active.mp a

theorem Grow.active_le (p : Grow f D (blank G B) x) : active x ⊆ D := by
  intro j a
  by_contra h
  exact mem_active.mp a (p.outside h)

/-- A finitely terminating choice of last event, independent of the choice. -/
theorem has_root (f : Policy G B) (D : Finset V) (x : Word G B) :
    ∃! q, Root f D q ∧ Grow f D q x := by
  suffices h : ∃ q, Root f D q ∧ Grow f D q x by
    obtain ⟨q,b,p⟩ := h
    exact ⟨q,⟨b,p⟩,fun y r => Grow.same_root r.1 b r.2 p⟩
  induction x using (measure fun t : Word G B => (active t).card).wf.induction with
  | h x ih =>
    by_cases b : Root f D x
    · exact ⟨x,b,.start⟩
    unfold Root at b
    push_neg at b
    obtain ⟨j,hj,y,m⟩ := b
    have lt : (active y).card < (active x).card := m.size ▸ Nat.lt_succ_self _
    obtain ⟨q,a,p⟩ := ih y lt
    exact ⟨q,a,p.step hj m⟩

def origin (f : Policy G B) (D : Finset V) (x : Word G B) : Word G B :=
  (has_root f D x).exists.choose

theorem origin_spec (f : Policy G B) (D : Finset V) (x : Word G B) :
    Root f D (origin f D x) ∧ Grow f D (origin f D x) x :=
  (has_root f D x).exists.choose_spec

theorem origin_eq (a : Root f D q) (p : Grow f D q x) : origin f D x = q :=
  (has_root f D x).unique (origin_spec _ _ _) ⟨a,p⟩

theorem Neighbours.origin_eq (h : Neighbours f D x y) : origin f D x = origin f D y := by
  obtain ⟨b,p⟩ := origin_spec f D x
  exact (ClockNetwork.origin_eq b (p.closed b h)).symm

end Finite

end ClockNetwork
