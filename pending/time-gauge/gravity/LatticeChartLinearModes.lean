import LatticeChartLinearFlow
import DeSitterFlowTransfer

/-! # Actual de Sitter transfers solve the exact variational equation -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)

open HJ.Flow (hubble size)
open HJ.Flow.DeSitter (Mode cauchy raw raw_action)
open LatticeTT (freq freq_pos freq_sq)

abbrev ModeData (S : Finset Site) (c : ℝ) :=
  (i : ↥S) → Fin 2 → Mode c (freq i.val.1.val)

def trajectory (m : ModeData S c) (τ : ℝ) : Input S :=
  (0,fun i b => (m i b).x τ,fun i b => (m i b).p τ)

theorem mode_ode (m : ModeData S c) (τ : ℝ) :
    HasDerivAt (trajectory m)
      (oscillator 1 (hubble c * τ) (trajectory m τ).2.1 (trajectory m τ).2.2) τ := by
  refine (hasDerivAt_const τ (0:ℝ)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun b => ?_
    change HasDerivAt (m i b).x (1 * (2 * (Real.exp (hubble c * τ) ^ 3)⁻¹ * (m i b).p τ)) τ
    convert (m i b).dx τ using 1
    rw [size,div_eq_mul_inv]
    ring
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun b => ?_
    change HasDerivAt (m i b).p
      (-(1 * (Real.exp (hubble c * τ) * freqSq i.val.1.val / 2 * (m i b).x τ))) τ
    convert (m i b).dp τ using 1
    rw [freq_sq,size]
    ring

theorem oscillator_time (hc : c ≠ 0) (r : ℝ) (x p : Coord S) :
    hubble c • oscillator (-4/c) r x p = oscillator 1 r x p := by
  ext <;> simp [oscillator,hubble] <;> field_simp

/-- τ is the homogeneous reference parameter, with log scale r = (-c/4) τ.
The differential is the one of the actual nonlinear chart vector field. -/
theorem Chart.modes (m : ModeData S c) (τ : ℝ)
    (h : Inside s u.t ((hubble c * τ,0,0) : Input S)) :
    HasDerivAt (trajectory m) (hubble c •
      fderiv ℝ (canonicalField (-4/c) u.H) (hubble c * τ,0,0) (trajectory m τ)) τ := by
  rw [u.linearization h,oscillator_time u.branch]
  exact mode_ode m τ

theorem trajectory_charge (m : ModeData S c) (τ σ : ℝ) :
    moment (trajectory m τ) = moment (trajectory m σ) := by
  funext j
  rw [moment_coord_sum,moment_coord_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := (m i 0).wronskian (m i 1) σ τ
  rw [mul_comm ((m i 0).p τ),mul_comm ((m i 0).p σ)] at hw
  exact congrArg ((i.val.1.val j:ℝ) * ·) hw

theorem trajectory_transfer (m : ModeData S c) (τ σ : ℝ) (i : ↥S) (b : Fin 2) :
    let k := freq i.val.1.val
    let a := trajectory m τ
    let d := trajectory m σ
    (raw c k τ σ).top (a.2.1 i b) (2*a.2.2 i b/k) = d.2.1 i b ∧
    (raw c k τ σ).bot (a.2.1 i b) (2*a.2.2 i b/k) = 2*d.2.2 i b/k :=
  raw_action (freq_pos (TensorForm.forward_ne i.val.1.property)) (m i b) τ σ

theorem modes_exist (c τ : ℝ) (x p : Coord S) :
    ∃ m : ModeData S c, trajectory m τ = (0,x,p) := by
  choose m hx hp using fun (i : ↥S) (b : Fin 2) =>
    cauchy (freq_pos (TensorForm.forward_ne i.val.1.property)) c τ (x i b) (p i b)
  exact ⟨m,Prod.ext rfl (Prod.ext (funext fun i => funext (hx i))
    (funext fun i => funext (hp i)))⟩

#print axioms Chart.modes
#print axioms trajectory_charge
#print axioms trajectory_transfer
#print axioms modes_exist
end ADM.Quantum.LatticeChart
