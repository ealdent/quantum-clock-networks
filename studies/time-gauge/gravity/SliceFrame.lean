import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # An open patch of spacelike immersion jets in 3+1 dimensions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


abbrev X := Fin 3 → ℝ
abbrev V := ℝ × X
abbrev J := X →L[ℝ] V
abbrev Cov := X →L[ℝ] ℝ
abbrev Jet := V × J
abbrev Metric := V → V →L[ℝ] V →L[ℝ] ℝ
abbrev Surface := X → V

/-- Patch of spacelike immersion jets with a smooth choice of unit normal.
The metric depends on the spacetime event alone. -/
structure Frame where
  dom : Set Jet
  isOpen : IsOpen dom
  g : Metric
  n : Jet → V
  up : Jet → Cov →L[ℝ] X
  smooth : ContDiffOn ℝ ∞ n dom
  smoothUp : ContDiffOn ℝ ∞ up dom
  sym : ∀ z ∈ dom, ∀ v w : V, g z.1 v w = g z.1 w v
  unit : ∀ z ∈ dom, g z.1 (n z) (n z) = -1
  orth : ∀ z ∈ dom, ∀ x : X, g z.1 (n z) (z.2 x) = 0
  pos : ∀ z ∈ dom, ∀ x : X, x ≠ 0 → 0 < g z.1 (z.2 x) (z.2 x)
  raise : ∀ z ∈ dom, ∀ (l : Cov) (x : X), g z.1 (z.2 (up z l)) (z.2 x) = l x

theorem Frame.smoothAt (f : Frame) {z : Jet} (hz : z ∈ f.dom) :
    ContDiffAt ℝ ∞ f.n z := f.smooth.contDiffAt (f.isOpen.mem_nhds hz)

theorem Frame.upAt (f : Frame) {z : Jet} (hz : z ∈ f.dom) :
    ContDiffAt ℝ ∞ f.up z := f.smoothUp.contDiffAt (f.isOpen.mem_nhds hz)
#print axioms Frame.smoothAt
#print axioms Frame.upAt

end ADM.Slice
