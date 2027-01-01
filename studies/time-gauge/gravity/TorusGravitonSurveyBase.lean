import TorusGravitonEdgeDevice
import TorusGravitonSampleEffects

/-! # Six high-frequency groups for vacuum launches at unknown scales -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

abbrev Tag := Fin 6
abbrev Scene := Parameters × ℂ

def multiple (j : Tag) : ℕ := if j = 5 then 2 else 1
def offset (j : Tag) : ℝ := ![0, 1, 2, Real.sqrt 2, 2 * Real.sqrt 2, 0] j
def carrier (n : ℕ) : ℝ := (n:ℝ)^4
def center (n : ℕ) (j : Tag) : ℝ := multiple j * carrier n + offset j

def turn (r : ℝ) : ℂ := Complex.exp (-2 * Complex.I * (r:ℂ))

def mob (b : ℝ) (z : ℂ) : ℂ := (z - b) / (1 - (b:ℂ) * z)

def profile (x t : ℝ) (z : ℂ) : ℂ :=
  mob (Real.tanh t) ((Real.tanh x:ℂ) * z)

def lag (p : Parameters) : ℝ := angle p.1 p.2.1 p.2.2

def signature (r : Scene) (j : Tag) : ℂ :=
  profile r.1.2.1 r.1.2.2 (r.2 ^ multiple j * turn (offset j * lag r.1))

def scene (n : ℕ) (p : Parameters) : Scene :=
  (p,turn (carrier n * lag p))

theorem turn_unit (r : ℝ) : ‖turn r‖ = 1 := by
  simp [turn,Complex.norm_exp,Complex.mul_re]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp only [turn,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem turn_zero : turn 0 = 1 := by simp [turn]

#print axioms turn_unit
#print axioms turn_add
#print axioms turn_zero

end ADM.Quantum.Osgood.Pair.Survey
