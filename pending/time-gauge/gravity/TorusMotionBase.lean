import TorusStaticBounds
import TorusComplementChart
import TorusInterpolationFlat
import TorusHomogeneousClock

/-! # The homogeneous comparison and the transverse wave energy -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}

/-- Normalized scalar, vector and matrix norms on the torus. -/
def L (f : R) := sqrt (avg (f*f))
def W (V : Vec R) := sqrt (avg (dot V V))
def M (B : Tensor R) := sqrt (avg (pair B B))
def G (X : Tensor R) := sqrt (TorusStaticCurv.energy X)
def J (X : Tensor R) := sqrt (∑ i, ∑ j,
  avg (pair (dT chart i (dT chart j X)) (dT chart i (dT chart j X))))
def H1 (X : Tensor R) := M X + G X
def H2 (X : Tensor R) := H1 X + J X

/-- Erase only the nonzero Fourier modes. -/
def low (d : TorusAtlas.State) : TorusAtlas.State := (d.1,(d.2.1.1,0),(d.2.2.1,0))
def high (x : Coord) : Coord := (0,x.2)
def waveQ (d : TorusAtlas.State) := frame (high d.2.1)
def waveP (u : Atlas s c) (d : TorusAtlas.State) := u.P d - u.P (low d)
def freeP (d : TorusAtlas.State) := frame (high d.2.2)
def excess (u : Atlas s c) (d : TorusAtlas.State) : ℝ := u.H d - u.H (low d)
def waveSize (d : TorusAtlas.State) := H2 (waveQ d) + M (freeP d)
def center (s : ℝ) : TorusAtlas.State := (s,0,0)
def alpha (c r : ℝ) := (2/c)*exp (-r)

theorem low_low (d : TorusAtlas.State) : low (low d) = low d := rfl
theorem low_center (s : ℝ) : low (center s) = center s := rfl
theorem excess_low (u : Atlas s c) (d : TorusAtlas.State) : excess u (low d) = 0 := by
  rw [excess,low_low,sub_self]

#print axioms low_low
#print axioms low_center
#print axioms excess_low

end ADM.Quantum.Motion
