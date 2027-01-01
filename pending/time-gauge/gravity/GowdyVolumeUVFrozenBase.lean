import GowdyVolumeUVShearGenerator
import GowdyVolumePhaseBase

/-! # Two spectral phases for a fixed instantaneous Jacobi row -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

def rho (g : ℝ) := Real.sqrt (1+g^2)
def tau (g : ℝ) := 1+g^2/2
def gap (g : ℝ) := g⁻¹ * rho g
def slow (g : ℝ) := g⁻¹ * ((tau g - rho g)/2)
def d (g : ℝ) := g^2 / (4 * rho g)
def e (g : ℝ) := (tau g - rho g)/(2 * rho g)

def spinor (g t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (phase (-(slow g)*t) * ((1+(e g:ℂ))*z.1 + (d g:ℂ)*z.2) -
     phase (-(slow g+gap g)*t) * ((e g:ℂ)*z.1 + (d g:ℂ)*z.2),
   phase (-(slow g+gap g)*t) * ((d g:ℂ)*z.1 + (1+(e g:ℂ))*z.2) -
     phase (-(slow g)*t) * ((d g:ℂ)*z.1 + (e g:ℂ)*z.2))

theorem spinor_zero (g : ℝ) (z : ℂ × ℂ) : spinor g 0 z = z := by
  apply Prod.ext <;> simp only [spinor,mul_zero,phase_zero] <;> ring

#print axioms rho
#print axioms tau
#print axioms gap
#print axioms slow
#print axioms d
#print axioms e
#print axioms spinor
#print axioms spinor_zero

end ADM.Gowdy.VolumeUV.Frozen
