import Formal.ClockFourDatesResult

/-!
Compress every joint physical effect to the logical ports using the tensor power of a rectangular isometry. The adversarial frame can be realized inside the occupied energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateLimit
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell pull)
open ShellSign (Allowed record dates outcome)
open UnitaryClock (Model total)
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (center prediction Inside Covers)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ}
variable {F G : I → X → ℂ} {f g : ℕ → X → ℂ} {H L : Y → ℝ}
variable {n m d t i j k s : ℕ} {v o : ℝ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)

def parallel (I : Type) [Fintype I] (E : Matrix Y X ℂ) :
    Matrix (I → Y) (I → X) ℂ := fun i j => ∏ k, E (i k) (j k)

omit [Fintype Y] in
theorem parallel_apply (E : Matrix Y X ℂ) (F : I → X → ℂ) :
    parallel I E *ᵥ tensor F = tensor (record E F) := by
  funext x
  simp only [parallel,ShellSign.record,tensor,Matrix.mulVec,dotProduct,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => E (x i) y * F i y)).symm

theorem isometry (I : Type) [Fintype I] (h : Iso E) : Iso (parallel I E) := by
  have v : (parallel I E)ᴴ * parallel I E = PortAverage.power I (Eᴴ * E) := by
    ext i j
    simp only [parallel,PortAverage.power,RayFrame.joint,Matrix.conjTranspose_apply,
      Complex.star_def,map_prod,Matrix.mul_apply,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun k z => conj (E z (i k)) * E z (j k))).symm
  rw [FrameShell.Iso,v,show Eᴴ*E=1 from h,PortAverage.identity]

theorem compressed (E : Matrix Y X ℂ) (F : I → X → ℂ) (U : Mat X) (M : Operator (I → Y)) :
    ShellSign.read E M (view F U) = RayFrame.read (pull (parallel I E) M) (view F U) := by
  have e : (fun i => FrameShell.send E (view F U i)) =
      view (record E (fun i => U *ᵥ F i)) 1 := by
    funext i
    rw [view,view,ShellSign.record,RayFrame.send,RayFrame.send,Matrix.one_mulVec,ShellSign.projector]
  rw [ShellSign.read,e,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    ← FrameShell.probability_eq,ShellSign.projector,parallel_apply]
  simp only [Matrix.one_mulVec]

theorem transfer (h : Iso E) (l : Shell E L o) (q : SparseCycle.Best F G v)
    (M : Operator (I → Y)) (k : Effect M) (H : Y → ℝ) (τ : ℝ) :
    ∃ W, Allowed L W ∧ ShellSign.score E H M F G τ W ≤ v := by
  obtain ⟨U,y,z⟩ := q.2 _ (FrameShell.valid (isometry I h) k)
  have a : Allowed L (FrameShell.extension E U) := ⟨FrameShell.extended h y,FrameShell.law l U⟩
  obtain ⟨b,r⟩ := ShellSign.remove a H τ
  refine ⟨_,b,?_⟩
  rw [ShellSign.score,r,RayFrame.chance,RayFrame.rate,ShellSign.lift h,ShellSign.lift h,
    compressed,compressed]
  exact z

end ClockNetwork.DateLimit
