import TorusHamiltonRescale
import TorusLapsePhysical

/-! # The full ADM metric velocity in scale and shape variables -/
noncomputable section
namespace ADM.Quantum.TorusMetric
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart LatticeAtlas
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


def normal (q P : Tensor R) := (2:ℝ) • both q P - pair q P • q

def bend (z : Q) (P : Tensor R) := (g z).w • normal (g z).q P

def drift (r : ℝ) (z : Q) (P : Tensor R) := Real.exp (-r) • bend z P

theorem sym_drift (r : ℝ) (z : Q) {P : Tensor R} (hp : Sym P) : Sym (drift r z P) := by
  intro i j
  simp only [drift,bend,normal,Pi.smul_apply,Pi.sub_apply,both_sym _ hp i j,(g z).sq i j]

theorem shifted_velocity (z : Q) (c : ℝ) (N : R) (X : Vec R) (P : Tensor R) (hp : Sym P) :
    motion z N X (initial z c P hp).P =
      N • ((-c/2 : ℝ) • (g z).q + bend z P) + lie chart X (g z).q := by
  have mom : (initial z c P hp).P = (c • (half R * (g z).v)) • (g z).b + P := by
    simp only [initial,volumeCovector,one_mul,smul_assoc]
  simp only [motion,mom,both_add,both_mul,(g z).lower_inverse,pair_add,pair_mul,
    (g z).trace_dim,bend,normal]
  congr 2
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_mul,map_add,map_sub,
    map_smul,map_ofNat,show eval x (half R) = 1/2 from rfl]
  linear_combination -c/2 * eval x ((g z).q i j) * e

#print axioms sym_drift
#print axioms shifted_velocity

end ADM.Quantum.TorusMetric
