import Formal.ClockUnitaryClockLaboratory
import Formal.ClockRayBasisWindow

/-!
A clock embedding does not change a single cycle product. This holds without requiring that it fill its entire energy shell.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}

def record (E : Matrix Y X ℂ) (f : I → X → ℂ) (i : I) := E *ᵥ f i

theorem inner (e : Iso E) (a b : X → ℂ) :
    dot (E *ᵥ a) (E *ᵥ b) = dot a b := by
  change star (E *ᵥ a) ⬝ᵥ (E *ᵥ b) = star a ⬝ᵥ b
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show Eᴴ * E = 1 from e,Matrix.one_mulVec]

omit [Fintype Y] in
theorem projector (E : Matrix Y X ℂ) (x : X → ℂ) :
    FrameShell.send E (ray x) = ray (E *ᵥ x) := by
  rw [FrameShell.send,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ray,Matrix.star_mulVec]

omit [Fintype I] in
theorem normal (e : Iso E) (u : Normal f) : Normal (record E f) :=
  fun i => (inner e _ _).trans (u i)

theorem loop (e : Iso E) (p : Equiv.Perm I) (f : I → X → ℂ) :
    loopValue p (record E f) = loopValue p f := by
  simp only [loopValue,record,inner e]

theorem test (e : Iso E) (u : Normal f) (v : Normal g) :
    Beats (record E f) (record E g) ↔ Beats f g := by
  rw [exact_test (normal e u) (normal e v),exact_test u v]
  simp only [loop e]

end ClockNetwork.ShellSign
