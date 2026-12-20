import Formal.ClockOddScorePorts

/-!
For any two conjugate Gram matrices the optimal score depends only on the imaginary part of the triangle. This includes repeated offsets and vanishing overlaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def source (f : Fin 3 → X → ℂ) := bundle (fun i => ray (f i))
def edge (f : Fin 3 → X → ℂ) := loopValue OddPower.turn f
def points (z : ℂ) := 1/2 + |z.im|/Real.sqrt 3

theorem available (h : Normal f) (i : Fin 3) : State (ray (f i)) := by
  refine ⟨ray_psd _,?_⟩
  rw [trace_ray,← dot_self,h i]

theorem pair (e : Mirror f g) (i j : Fin 3) :
    (ray (f i)*ray (f j)).trace = (ray (g i)*ray (g j)).trace := by
  rw [LateSign.swap_trace,LateSign.swap_trace,e i j,e j i,dual,dual,mul_comm]

theorem phase (f : Fin 3 → X → ℂ) :
    CycleProbe.phase (ray (f 0)) (ray (f 1)) (ray (f 2)) = edge f := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors,edge,loopValue,Fin.prod_univ_three,
    show OddPower.turn 0=2 by decide,show OddPower.turn 1=0 by decide,
    show OddPower.turn 2=1 by decide]
  change dot (f 0) (f 1) * dot (f 1) (f 2) * dot (f 2) (f 0) = _
  ring

theorem logical (h : Normal f) (b : Normal g) (e : Mirror f g) :
    CycleMaximum.Exact (source f) (source g) (points (edge f)) := by
  have p := FrameOrder.products (available h 0) (available h 1) (available h 2)
    (available b 0) (available b 1) (available b 2) (pair e 0 1) (pair e 1 2) (pair e 0 2)
  rw [phase f,phase g,show edge g = conj (edge f) from reflected e _,FrameOrder.imaginary_axis] at p
  exact p

theorem transfer (r : Iso E) (e : Mirror f g) : Mirror (record E f) (record E g) := by
  intro i j
  simp only [ShellSign.record,ShellSign.inner r,e i j]

theorem encode (r : Iso E) (h : Normal f) (b : Normal g) (e : Mirror f g) :
    CycleMaximum.Exact (source (record E f)) (source (record E g)) (points (edge f)) := by
  have p := logical (ShellSign.normal r h) (ShellSign.normal r b) (transfer r e)
  rwa [edge,ShellSign.loop r] at p

end ClockNetwork.OddScore
