import TorusQuadraticSchrodingerContinuous
import TorusQuadraticSchrodingerUnique

/-! # Schrödinger evolution on the neutral Hilbert space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

open AntiWick.Infinite (neutral neutral_closed)

theorem H_neutral (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : regular x) (hn : x ∈ neutral) :
    (hamiltonian s c A t).H ⟨x,regular_mem s c A t hx⟩ ∈ neutral :=
  neutral_closed.mem_of_tendsto (core_tendsto s c A hx t)
    (Eventually.of_forall fun N => core_neutral s c A N t hn)

/-- The graph action, restricted to a regular translation-neutral input. -/
def physicalH (s c : ℝ) (A : Finset Site) (t : ℝ) (x : ↥neutral) (hx : regular x.val) :
    ↥neutral :=
  ⟨(hamiltonian s c A t).H ⟨x.val,regular_mem s c A t hx⟩,H_neutral s c A t hx x.property⟩

end Schrodinger

open AntiWick.Infinite (neutral)
open Schrodinger (physicalH)

theorem physicalU_derivative (s c : ℝ) (A : Finset Site) (r t : ℝ)
    {x : ↥neutral} (hx : regular x.val) :
    HasDerivAt (fun q => physicalU s c A r q x)
      ((-Complex.I) • physicalH s c A t (physicalU s c A r t x)
        (propagate_preserves_regular s c A r t hx)) t := by
  have h := propagate_derivative s c A r t hx
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_subtype_rng]
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  exact h

theorem physicalU_schrodinger (s c : ℝ) (A : Finset Site) (r t : ℝ)
    {x : ↥neutral} (hx : regular x.val) :
    Complex.I • deriv (fun q => physicalU s c A r q x) t =
      physicalH s c A t (physicalU s c A r t x)
        (propagate_preserves_regular s c A r t hx) := by
  rw [(physicalU_derivative s c A r t hx).deriv,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem physicalU_C1 (s c : ℝ) (A : Finset Site) (r : ℝ)
    {x : ↥neutral} (hx : regular x.val) :
    ContDiff ℝ 1 (fun t => physicalU s c A r t x) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t =>
    (physicalU_derivative s c A r t hx).differentiableAt,?_⟩
  have h : deriv (fun t => physicalU s c A r t x) =
      fun t => (-Complex.I) • physicalH s c A t (physicalU s c A r t x)
        (propagate_preserves_regular s c A r t hx) :=
    funext fun t => (physicalU_derivative s c A r t hx).deriv
  rw [h]
  exact ((Schrodinger.graph_continuous s c A r hx).subtype_mk
    (fun t => Schrodinger.H_neutral s c A t (propagate_preserves_regular s c A r t hx)
      (propagate_neutral s c A r t x.property))).const_smul _

#print axioms propagate_derivative
#print axioms propagate_C1
#print axioms Schrodinger.Solves.unique
#print axioms Schrodinger.H_neutral
#print axioms physicalU_derivative
#print axioms physicalU_schrodinger
#print axioms physicalU_C1

end ADM.Quantum.Osgood.Quadratic
