import GowdyArealReductionVariation

/-! # Hamiltonian variation in the field and scale simultaneously -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open ArealCharge (line)
variable {e : Data}

def velocityPair (ε L R : ℝ) (d e : Data) :=
  ∫ x in 0..2*π,
    ε * d.p x / L * e.p x -
    ε * (deriv (deriv d.g) x / L - L*d.g x/(4*R^2)) * e.g x

theorem velocity_pair (hd : d.Circle) (he : e.Circle) (ε L R : ℝ) :
    velocityPair ε L R d e =
      ε/(2*L) * (2 * ∫ x in 0..2*π, gradPair d e x) +
      ε*L/(8*R^2) * (2 * ∫ x in 0..2*π, d.g x * e.g x) := by
  have h₁ : ContDiff ℝ 1 (deriv d.g) := d.g2.deriv'
  have h₂ := (d.p1.continuous.mul e.p1.continuous).sub
    ((h₁.continuous_deriv le_rfl).mul e.g2.continuous)
  have h₃ := d.g2.continuous.mul e.g2.continuous
  rw [by_parts hd he,←mul_assoc (ε/(2*L)) 2,←mul_assoc (ε*L/(8*R^2)) 2,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add ((continuous_const.mul h₂).intervalIntegrable _ _)
      ((continuous_const.mul h₃).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem first_variation (hL : 0 < L) (hR : 0 < R) (hd : d.Circle) (he : e.Circle)
    (ε u : ℝ) :
    HasDerivAt (fun t => energyAt ε R (line d e t) (log L + t*u))
      (deriv (energyAt ε R d) (log L) * u + velocityPair ε L R d e) 0 := by
  have he₀ := ((((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (log L))).exp
  have hh := (((hasDerivAt_const (0:ℝ) ε).div (he₀.const_mul 2) (by positivity)).mul
      (kinetic_rate d e)).add (((he₀.const_mul ε).div_const (8*R^2)).mul (square_rate d e))
  have hz : line d e 0 = d :=
    Data.ext (fun x => by simp [line]) (fun x => by simp [line])
  rw [velocity_pair hd he,(force_deriv hL hR ε d).deriv]
  unfold pressure
  rw [intervalIntegral.integral_sub ((continuous_const.mul (kinetic_cont d)).intervalIntegrable _ _)
        ((continuous_const.mul (square_cont d)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  convert hh using 1
  simp only [Pi.div_apply,zero_mul,add_zero,exp_log hL,hz,one_mul]
  field_simp
  ring

#print axioms velocity_pair
#print axioms first_variation

end ADM.Gowdy.ArealReduction
