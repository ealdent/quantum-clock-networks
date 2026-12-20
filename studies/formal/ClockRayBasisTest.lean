import Formal.ClockRayBasisSelect

/-!
If every enlarged selection can be aligned, choose one alignment of the selected rays. All candidate alignments coincide on the whole family, so the single alignment works everywhere.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

def take (f : Y → X → ℂ) (s : Finset Y) (i : s) := f i.val

theorem prepared (h : Normal f) (s : Finset Y) : Normal (take f s) := fun i => h i.val

theorem restrict (p : RayFrame.Same f g) (s : Finset Y) :
    RayFrame.Same (take f s) (take g s) := by
  obtain ⟨U,h,e⟩ := p
  exact ⟨U,h,fun i => e i.val⟩

variable [Fintype Y]

theorem local_to_global (b : Determines f s univ)
    (p : ∀ i, RayFrame.Same (take f (insert i s)) (take g (insert i s))) :
    RayFrame.Same f g := by
  rcases isEmpty_or_nonempty Y with e|en
  · exact ⟨1,UnitaryAverage.identity X,fun i => isEmptyElim i⟩
  obtain ⟨a⟩ := en
  obtain ⟨U,h,k⟩ := p a
  refine ⟨U,h,?_⟩
  intro i
  obtain ⟨V,w,l⟩ := p i
  have r : Agree f s U V := by
    intro j q
    exact (k ⟨j,mem_insert_of_mem q⟩).trans (l ⟨j,mem_insert_of_mem q⟩).symm
  exact (b U V h w r i (mem_univ _)).trans (l ⟨i,mem_insert_self ..⟩)

theorem tested (u : Normal f) (v : Normal g) (b : Determines f s univ) :
    Beats f g ↔ ∃ i, Beats (take f (insert i s)) (take g (insert i s)) := by
  constructor
  · intro a
    by_contra! e
    refine RayFrame.excludes (local_to_global b ?_) a
    intro i
    by_contra p
    exact e i ((criterion (prepared u _) (prepared v _)).mpr p)
  rintro ⟨i,a⟩
  exact (criterion u v).mpr fun p => RayFrame.excludes (restrict p _) a

end ClockNetwork.RayBasis
