import Formal.ClockLateSignTriangle
import Formal.ClockFrameOrderCalendar
import Formal.ClockSpreadPairRays

/-!
Exact minimax score for three selected ports under an unknown common basis. Reversal conjugates the three-cycle and preserves all two-cycle traces.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def sample (f : ℕ → X → ℂ) (i j : ℕ) :=
  CycleProbe.copies (ray (f 0)) (ray (f i)) (ray (f (i+j)))

theorem prepared (u : Orbit f) (i : ℕ) : State (ray (f i)) := by
  refine ⟨ray_psd _,?_⟩
  rw [trace_ray,← dot_self,u.normal]

theorem swap_trace (x y : X → ℂ) : (ray x * ray y).trace = dot x y * dot y x := by
  rw [ray,ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_smul,dotProduct_comm x,smul_eq_mul]
  rfl

theorem same_pairs (e : Mirror f g) (i j : ℕ) :
    (ray (f i)*ray (f j)).trace = (ray (g i)*ray (g j)).trace := by
  rw [swap_trace,swap_trace,e i j,e j i,dual,dual,mul_comm]

theorem phase_eq (u : Orbit f) (i j : ℕ) :
    CycleProbe.phase (ray (f 0)) (ray (f i)) (ray (f (i+j))) = triangle f i j := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors,edges u]
  rfl

theorem odds (u : Orbit f) (v : Orbit g) (e : Mirror f g) (i j : ℕ) :
    CycleMaximum.Exact (sample f i j) (sample g i j)
      (1/2 + |(triangle f i j).im|/Real.sqrt 3) := by
  have p := FrameOrder.products (prepared u 0) (prepared u i) (prepared u (i+j))
    (prepared v 0) (prepared v i) (prepared v (i+j))
    (same_pairs e 0 i) (same_pairs e i (i+j)) (same_pairs e 0 (i+j))
  rw [phase_eq u,phase_eq v,reversed e,FrameOrder.imaginary_axis] at p
  exact p

end ClockNetwork.LateSign
