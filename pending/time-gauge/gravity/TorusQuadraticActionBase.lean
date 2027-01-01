import TorusQuadraticPhysical
import TorusQuadraticCoreDiagonal
import TorusQuadraticHeisenberg
import TorusQuadraticMomentLimit

/-! # Invariance of the total-number domain under the untruncated propagator -/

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
open Pair (waveDen waveNum gain)

/-- Common domain of the total number operator, with its graph norm expressed
by the increasing family of bounded weights. -/
def regular (x : Space) : Prop := ∃ C : ℝ, ∀ N : ℕ, ‖W N x‖ ≤ C

theorem regular_iff (x : Space) :
    regular x ↔ Summable (fun μ : AllOcc => ((μ.card:ℝ)+1)^2 * ‖x μ‖^2) :=
  W_domain x

theorem regular_of_cap (hx : ParticleCap x n) : regular x :=
  ⟨((n:ℝ)+1) * ‖x‖,fun N => W_cap N hx⟩

theorem regular_basis (μ : AllOcc) : regular (basis AllMode μ) :=
  regular_of_cap (cap_basis μ)

theorem cutoff_tendsto (s c : ℝ) (A : Finset Site) (r t : ℝ) (x : Space) :
    Tendsto (fun N => (corePath s c A N).evolve 1 r t x) atTop
      (𝓝 (propagate s c A r t x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [cutoff_uniform s c A (max |r| |t|) x he] with N hN
  rw [dist_eq_norm]
  exact hN r t (le_max_left ..) (le_max_right ..)

theorem cutoff_regular (s c : ℝ) (A : Finset Site) (r t : ℝ) (hx : regular x) :
    ∃ C : ℝ, ∀ N, ‖W N ((corePath s c A N).evolve 1 r t x)‖ ≤ C := by
  obtain ⟨K,hK,hg⟩ := W_growth s c A (max |r| |t|)
  obtain ⟨B,hB⟩ := hx
  exact ⟨K*B,fun N => (hg N r t (le_max_left ..) (le_max_right ..) x).trans
    (mul_le_mul_of_nonneg_left (hB N) hK.le)⟩

theorem propagate_preserves_regular (s c : ℝ) (A : Finset Site) (r t : ℝ)
    (hx : regular x) : regular (propagate s c A r t x) := by
  obtain ⟨C,hC⟩ := cutoff_regular s c A r t hx
  exact ⟨C,W_bound_of_tendsto (cutoff_tendsto s c A r t x) hC⟩

theorem propagate_regular_iff (s c : ℝ) (A : Finset Site) (r t : ℝ) (x : Space) :
    regular (propagate s c A r t x) ↔ regular x := by
  refine ⟨fun h => ?_,propagate_preserves_regular s c A r t⟩
  have h' := propagate_preserves_regular s c A t r h
  rwa [propagate_comp,propagate_self] at h'

#print axioms regular_iff
#print axioms regular_of_cap
#print axioms propagate_preserves_regular
#print axioms propagate_regular_iff

end ADM.Quantum.Osgood.Quadratic
