import GowdyArealReductionPair

/-! # The gravitational force conjugate to the logarithm of scale -/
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

def kinetic (d : Data) (x : ℝ) := d.p x^2 + deriv d.g x^2
def square (d : Data) (x : ℝ) := d.g x^2

def energyAt (ε R : ℝ) (d : Data) (l : ℝ) :=
  ε/(2*exp l) * (∫ x in 0..2*π, kinetic d x) +
  ε*exp l/(8*R^2) * (∫ x in 0..2*π, square d x)

def pressure (ε L R : ℝ) (d : Data) (x : ℝ) :=
  ε/(2*L) * kinetic d x - ε*L/(8*R^2) * square d x

theorem kinetic_cont (d : Data) : Continuous (kinetic d) :=
  (d.p1.continuous.pow 2).add ((d.g2.continuous_deriv (by norm_num)).pow 2)

theorem square_cont (d : Data) : Continuous (square d) := d.g2.continuous.pow 2

theorem pressure_cont (ε L R : ℝ) (d : Data) : Continuous (pressure ε L R d) :=
  (continuous_const.mul (kinetic_cont d)).sub (continuous_const.mul (square_cont d))

theorem energy_integral (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (d : Data) :
    energyAt ε R d (log L) =
      ∫ x in 0..2*π, ε * ArealCanonical.energy L R (d.g x) (d.p x) (deriv d.g x) := by
  rw [energyAt,exp_log hL,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((continuous_const.mul (kinetic_cont d)).intervalIntegrable _ _)
        ((continuous_const.mul (square_cont d)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold kinetic square ArealCanonical.energy
  field_simp
  ring

theorem force_deriv (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (d : Data) :
    HasDerivAt (energyAt ε R d) (-(∫ x in 0..2*π, pressure ε L R d x)) (log L) := by
  let X := ∫ x in 0..2*π, kinetic d x
  let Y := ∫ x in 0..2*π, square d x
  have he := hasDerivAt_exp (log L)
  have hh := (((hasDerivAt_const (log L) ε).div (he.const_mul 2) (by positivity)).mul_const X).add
    (((he.const_mul ε).div_const (8*R^2)).mul_const Y)
  unfold pressure
  rw [intervalIntegral.integral_sub ((continuous_const.mul (kinetic_cont d)).intervalIntegrable _ _)
        ((continuous_const.mul (square_cont d)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  convert hh using 1
  simp only [X,Y,exp_log hL]
  field_simp
  ring

theorem pressure_eval (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (d : Data) (x : ℝ) :
    pressure ε L R (normalize ε L R d) x =
      ε * ((d.p x^2 + d.p x*d.g x) / (2*(R/L)) + (R/L)*deriv d.g x^2/2) := by
  have hv : deriv (normalize ε L R d).g x = √R * deriv d.g x :=
    (((d.g2.differentiable (by norm_num) x).hasDerivAt).const_mul (√R)).deriv
  rw [pressure,kinetic,square,hv]
  simp only [normalize,P,Q,mul_pow,div_pow,Real.sq_sqrt hR.le,hε]
  field_simp
  ring

#print axioms kinetic_cont
#print axioms square_cont
#print axioms pressure_cont
#print axioms energy_integral
#print axioms force_deriv
#print axioms pressure_eval

end ADM.Gowdy.ArealReduction
