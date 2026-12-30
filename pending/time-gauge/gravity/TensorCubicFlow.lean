import TensorCubicLaboratory
import ParityCayleyEstimate

/-! # A genuine coupling group with exactly the integrated Einstein derivative -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

open Wick
open scoped ComplexConjugate

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

/-- The perturbation in the Hamiltonian has sign minus. -/
def flow (α : ℝ) := (h.extend e u).evolve (-α)

theorem flow_zero (x : fixed e) : h.flow e u 0 x = x := by simp [flow]

theorem flow_add (a b : ℝ) (x : fixed e) :
    h.flow e u (a+b) x = h.flow e u a (h.flow e u b x) := by
  rw [flow,neg_add,(h.extend e u).evolve_add]
  rfl

theorem flow_continuous (x : fixed e) :
    Continuous (fun α => h.flow e u α x) :=
  ((h.extend e u).evolve_continuous x).comp continuous_neg

theorem flow_initial (α : ℝ) {x y : fixed e} (hg : (x,y) ∈ (h.generator e u).graph) :
    HasDerivAt (fun a : ℝ => h.flow e u a x) (Complex.I • h.flow e u α y) α := by
  have r := ((h.extend e u).evolve_derivative_of_graph (-α) hg).scomp α (hasDerivAt_id' α).neg
  rw [neg_smul,one_smul,neg_smul,neg_neg] at r
  exact r

theorem flow_derivative :
    HasDerivAt (fun α : ℝ => h.flow e u α (Torus.state e c u)) (pulse e s t c u f) 0 := by
  have r := h.flow_initial e u 0 (h.ground e u)
  rw [flow_zero,h.image_eq] at r
  exact r

def power (n : ℕ) : fixed e :=
  ((h.step e u ^ n) (promote e c u (Wick.vacuum e c u))).val

theorem power_zero : h.power e u 0 = Torus.state e c u := by
  rw [power,pow_zero]
  exact Wick.vacuum_val _ _ _

theorem power_one : h.power e u 1 = image (s:=s) (t:=t) (c:=c) (f:=f) e u := by
  rw [power,pow_one,step,promote,action_core _ _ _ _ _ (h.symmetry e),vacuum_act]
  rfl

theorem power_in (n : ℕ) : (h.power e u n,h.power e u (n+1)) ∈ (h.generator e u).graph :=
  h.powers e u (promote e c u (Wick.vacuum e c u)) n

theorem limit_power (n : ℕ) :
    Tendsto (fun K => ((finiteOp e c u (matrix e s t c f) K ^ n)
      (Wick.vacuum e c u)).val) atTop (𝓝 (h.power e u n)) :=
  core_powers_limit _ _ _ _ (h.matrix_rapid h.ne e) (h.symmetry e) _ n

theorem flow_error (a : ℝ) :
    ‖h.flow e u a (Torus.state e c u) - Torus.state e c u - a • pulse e s t c u f‖ ≤
      a^2/2 * ‖h.power e u 2‖ := by
  have r := (h.extend e u).evolve_error (-a) (h.power_in e u 0) (h.power_in e u 1)
  rw [h.power_zero,zero_add,h.power_one,neg_sq,neg_smul,neg_smul,smul_neg,neg_neg,
    h.image_eq] at r
  exact r

#print axioms flow_add
#print axioms flow_derivative
#print axioms power_in
#print axioms limit_power
#print axioms flow_error

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
