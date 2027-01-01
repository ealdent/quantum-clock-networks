import GowdyCrossCauchy
import GowdyCauchyBand

/-! # Two-wave Cauchy data in characteristic coordinates

Both data sets use p = s times the time derivative of the corresponding
field at launch. The first characteristic pair differentiates φ − log T.
The second differentiates ψ, weighted by exp(φ − log T). -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def initial (s : ℝ) (d e : Cauchy.Data) : Profile := fun i x =>
  if i.2 then d.p x / s - 1/s - speed i.1 * deriv d.g x
  else exp (d.g x - log s) * (e.p x / s - speed i.1 * deriv e.g x)

def fields (φ ψ : Field) : Bundle := fun i p =>
  if i.2 then dt φ p - 1/p.1 - speed i.1 * dx φ p
  else exp (φ p - log p.1) * (dt ψ p - speed i.1 * dx ψ p)

structure Waves (φ ψ : Field) : Prop where
  phi : Smooth2 φ
  psi : Smooth2 ψ
  period_phi : Periodic φ
  period_psi : Periodic ψ
  one : ∀ p : ℝ × ℝ, 0 < p.1 → first φ ψ p = 0
  two : ∀ p : ℝ × ℝ, 0 < p.1 → second φ ψ p = 0

def Trace (s : ℝ) (d e : Cauchy.Data) (φ ψ : Field) : Prop :=
  ∀ x, φ (s,x) = d.g x ∧ s * dt φ (s,x) = d.p x ∧
    ψ (s,x) = e.g x ∧ s * dt ψ (s,x) = e.p x

#print axioms initial
#print axioms fields
#print axioms Waves
#print axioms Waves.phi
#print axioms Waves.psi
#print axioms Waves.period_phi
#print axioms Waves.period_psi
#print axioms Waves.one
#print axioms Waves.two
#print axioms Trace

end ADM.Gowdy.Cross.Char
