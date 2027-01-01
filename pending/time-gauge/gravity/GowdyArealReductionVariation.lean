import GowdyArealReductionBack

/-! # First variations of the canonical field energy -/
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

theorem quadratic {A B C : ℝ → ℝ} {J : ℝ → ℝ → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hC : Continuous C)
    (h : ∀ t x, J t x = A x + 2*t*B x + t^2*C x) :
    HasDerivAt (fun t => ∫ x in 0..2*π, J t x) (2 * ∫ x in 0..2*π, B x) 0 := by
  have he (t : ℝ) :
      (∫ x in 0..2*π, J t x) = (∫ x in 0..2*π, A x) +
        2*t*(∫ x in 0..2*π, B x) + t^2*(∫ x in 0..2*π, C x) := by
    simp_rw [h]
    rw [intervalIntegral.integral_add
      ((hA.add (continuous_const.mul hB)).intervalIntegrable _ _)
      ((continuous_const.mul hC).intervalIntegrable _ _),
      intervalIntegral.integral_add (hA.intervalIntegrable _ _)
      ((continuous_const.mul hB).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [he]
  have hi := hasDerivAt_id' (0:ℝ)
  simpa using
    ((((hi.const_mul 2).mul_const (∫ x in 0..2*π, B x)).const_add
      (∫ x in 0..2*π, A x)).add ((hi.pow 2).mul_const (∫ x in 0..2*π, C x)))

def gradPair (d e : Data) (x : ℝ) :=
  d.p x * e.p x + deriv d.g x * deriv e.g x

theorem kinetic_rate (d e : Data) :
    HasDerivAt (fun t => ∫ x in 0..2*π, kinetic (line d e t) x)
      (2 * ∫ x in 0..2*π, gradPair d e x) 0 := by
  have hc : Continuous (gradPair d e) :=
    (d.p1.continuous.mul e.p1.continuous).add
      ((d.g2.continuous_deriv (by norm_num)).mul (e.g2.continuous_deriv (by norm_num)))
  refine quadratic (J:=fun t => kinetic (line d e t)) (kinetic_cont d) hc (kinetic_cont e) ?_
  intro t x
  have hd : deriv (line d e t).g x = deriv d.g x + t*deriv e.g x :=
    ((d.g2.differentiable (by norm_num) x).hasDerivAt.add
      ((e.g2.differentiable (by norm_num) x).hasDerivAt.const_mul t)).deriv
  simp only [kinetic,gradPair,hd]
  simp only [line]
  ring

theorem square_rate (d e : Data) :
    HasDerivAt (fun t => ∫ x in 0..2*π, square (line d e t) x)
      (2 * ∫ x in 0..2*π, d.g x * e.g x) 0 := by
  refine quadratic (J:=fun t => square (line d e t)) (square_cont d)
    (d.g2.continuous.mul e.g2.continuous) (square_cont e) ?_
  intro t x
  simp only [square,line]
  ring

theorem by_parts (hd : d.Circle) (he : e.Circle) :
    (∫ x in 0..2*π, gradPair d e x) =
      ∫ x in 0..2*π, d.p x * e.p x - deriv (deriv d.g) x * e.g x := by
  have h₁ := d.g2.continuous_deriv (by norm_num)
  have h₂ : ContDiff ℝ 1 (deriv d.g) := d.g2.deriv'
  have h₃ := h₂.continuous_deriv le_rfl
  have h₄ := e.g2.continuous_deriv (by norm_num)
  have h₅ := d.p1.continuous.mul e.p1.continuous
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=2*π) h₁.continuousOn e.g2.continuous.continuousOn
    (fun x _ => (h₂.differentiable le_rfl x).hasDerivAt)
    (fun x _ => (e.g2.differentiable (by norm_num) x).hasDerivAt)
    (h₃.intervalIntegrable _ _) (h₄.intervalIntegrable _ _)
  have h₆ : deriv d.g (2*π) = deriv d.g 0 := by simpa using Data.periodic_deriv hd.1 0
  have h₇ : e.g (2*π) = e.g 0 := by simpa using he.1 0
  rw [h₆,h₇,sub_self,zero_sub] at hi
  unfold gradPair
  rw [intervalIntegral.integral_add (h₅.intervalIntegrable _ _) ((h₁.mul h₄).intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₅.intervalIntegrable _ _)
      ((h₃.mul e.g2.continuous).intervalIntegrable _ _),hi,sub_eq_add_neg]

#print axioms quadratic
#print axioms kinetic_rate
#print axioms square_rate
#print axioms by_parts

end ADM.Gowdy.ArealReduction
