import GowdyCrossTravelling
import GowdyCrossNoetherMean

/-! # Non-diagonal global vacuum data with independent spatial and velocity modes -/
noncomputable section
namespace ADM.Gowdy.Cross.Fold
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Set Cauchy Noether
open Canonical (secondOriginal slice_trace develop)
variable {A B C m : ℝ} {φ ψ γ : Field}

def rest : Data where
  g := fun _ => 0
  p := fun _ => 0
  g2 := contDiff_const
  p1 := contDiff_const

/-- The spatial and velocity amplitudes of the second polarization are independent. -/
def mode (A B C : ℝ) : Data where
  g x := A * sin x
  p x := B * sin x + C
  g2 := contDiff_const.mul contDiff_sin
  p1 := (contDiff_const.mul contDiff_sin).add contDiff_const

theorem rest_circle : rest.Circle := ⟨fun _ => rfl,fun _ => rfl⟩

theorem mode_circle (A B C : ℝ) : (mode A B C).Circle := by
  constructor <;> intro x <;> simp [mode,sin_add_two_pi]

theorem charge (A B C : ℝ) : rest.momentum + (mode A B C).momentum = 0 := by
  have h (x : ℝ) : deriv (mode A B C).g x = A * cos x :=
    ((Real.hasDerivAt_sin x).const_mul A).deriv
  have e : (∫ x in 0..2*π, sin x * cos x) = 0 := by
    simp
  have he (x : ℝ) : (mode A B C).p x * deriv (mode A B C).g x = B*A*(sin x*cos x) + C*A*cos x := by
    rw [h]
    simp only [mode]
    ring
  unfold Data.momentum
  simp only [he]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,e]
  simp only [integral_cos,sin_two_pi,sin_zero]
  simp [rest]

abbrev Solution (A B C m : ℝ) (φ ψ γ : Field) :=
  Canonical.Development 1 1 1 m rest (mode A B C) φ ψ γ

theorem exists_solution (A B C m : ℝ) : ∃ φ ψ γ, Solution A B C m φ ψ γ := by
  obtain ⟨φ,ψ,γ,h,_⟩ := develop (ε := 1) (L := 1) (R := 1)
    (by norm_num) zero_lt_one zero_lt_one rest_circle (mode_circle A B C) (charge A B C) m
  exact ⟨φ,ψ,γ,h⟩

theorem trace (h : Solution A B C m φ ψ γ) (x : ℝ) :
    φ (1,x) = 0 ∧ dt φ (1,x) = 0 ∧ ψ (1,x) = A * sin x ∧ dt ψ (1,x) = B * sin x + C ∧
    dx ψ (1,x) = A * cos x := by
  have ht := (slice_trace (by norm_num) (by norm_num) (by norm_num)).mp h.slice x
  have hy := h.slice.yx x
  have he : deriv (mode A B C).g x = A * cos x := ((Real.hasDerivAt_sin x).const_mul A).deriv
  rw [he,div_one] at hy
  norm_num [ArealReduction.original,secondOriginal,rest,mode] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,hy.symm⟩

theorem mixed (h : Solution A B C m φ ψ γ) (hA : A ≠ 0) :
    Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 ∧ ¬ DiagonalOn φ ψ (𝓝 (1,0)) := by
  obtain ⟨_,hφ,_,_,hx⟩ := trace h 0
  have hy := h.slice.qx zero_lt_one zero_lt_one h.phi.regular 0
  norm_num [rest,ArealCanonical.Q] at hy
  have hn : Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 := by
    apply (mixed_curvature_ne_iff h.phi.regular h.psi.regular h.metric.smooth.regular _
      zero_lt_one).mpr
    simp [jac,hφ,←hy,hx,Ne.symm hA]
  exact ⟨hn,no_local_diagonal_of_mixed h.phi.regular h.psi.regular h.metric.smooth.regular
    _ zero_lt_one hn⟩

#print axioms rest_circle
#print axioms mode_circle
#print axioms charge
#print axioms exists_solution
#print axioms trace
#print axioms mixed

end ADM.Gowdy.Cross.Fold
