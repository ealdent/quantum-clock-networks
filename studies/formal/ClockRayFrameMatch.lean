import Formal.ClockRayFrameStep

/-!
Matching ordered Gram matrices suffice for a single common change of basis, including dependent vectors and repeated labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}

theorem preserve (h : BasisChange U) (v w : X → ℂ) :
    dot (U *ᵥ v) (U *ᵥ w) = dot v w := by
  change star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show U.conjTranspose*U=1 from h,Matrix.one_mulVec]

theorem send (U : Mat X) (v : X → ℂ) :
    changeBasis U (ray v) = ray (U *ᵥ v) := by
  rw [changeBasis,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ray,Matrix.star_mulVec]

variable {f g : Y → X → ℂ}

omit [Fintype Y] in
theorem finite (p : ∀ i j, dot (f i) (f j) = dot (g i) (g j)) (s : Finset Y) :
    ∃ U : Mat X, BasisChange U ∧ ∀ i ∈ s, U *ᵥ (f i) = g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,UnitaryAverage.identity _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,h,u⟩ := ih
    have d := (preserve h (f i) (f i)).trans (p i i)
    obtain ⟨U,e,a,b⟩ := one_step d
    refine ⟨_,UnitaryAverage.compose e h,?_⟩
    intro j q
    rw [← Matrix.mulVec_mulVec]
    rcases mem_insert.mp q with rfl|r
    · exact a
    refine (b _ ((preserve h _ _).trans ?_)).trans (u j r)
    rw [p,u _ r]

theorem gram :
    (∃ U : Mat X, BasisChange U ∧ ∀ i, U *ᵥ (f i) = g i) ↔
      (∀ i j, dot (f i) (f j) = dot (g i) (g j)) := by
  constructor
  · rintro ⟨U,h,u⟩ i j
    rw [← u i,← u j,preserve h]
  intro p
  obtain ⟨U,h,u⟩ := finite p univ
  exact ⟨U,h,fun i => u _ (mem_univ i)⟩

end ClockNetwork.RayFrame
