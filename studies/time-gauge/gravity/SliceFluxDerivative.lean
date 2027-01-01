import SliceFluxPhase

/-! # Spatial derivatives include the tilt of the graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem d_arg (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (x : Point) (i : I) :
    HasDerivAt (fun u : ℝ => arg T w p r (x + u • axis i))
      (w * eval x (chart.d i T) - (p i:ℝ)) 0 := by
  have hp : HasDerivAt (fun u : ℝ => LocalHessian.phase p (x+u • axis i)) (p i:ℝ) 0 := by
    simp only [LocalHessian.phase_axis]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (p i:ℝ)).const_add (LocalHessian.phase p x))
  simpa only [arg,zero_smul,add_zero] using
    ((((hasDerivAt_axis i T x 0).const_mul w).sub hp).add_const r)

theorem d_S (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (i : I) :
    chart.d i (S T w p r) = w • (chart.d i T * C T w p r) - (p i:ℝ) • C T w p r := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (S T w p r) x 0
  simp only [S_eval,zero_smul,add_zero] at h
  rw [h.unique (d_arg T w p r x i).sin,map_sub,map_smul,map_mul,map_smul,C_eval]
  simp only [zero_smul,add_zero,smul_eq_mul]
  ring

theorem d_C (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (i : I) :
    chart.d i (C T w p r) = (p i:ℝ) • S T w p r - w • (chart.d i T * S T w p r) := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (C T w p r) x 0
  simp only [C_eval,zero_smul,add_zero] at h
  rw [h.unique (d_arg T w p r x i).cos,map_sub,map_smul,map_smul,map_mul,S_eval]
  simp only [zero_smul,add_zero,smul_eq_mul]
  ring

#print axioms d_arg
#print axioms d_S
#print axioms d_C

end ADM.Slice.GraphFlux
