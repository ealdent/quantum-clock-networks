import SliceFluxDerivative
import LatticeTTNorm

/-! # Cancellation and the degenerate equal-frequency term -/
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
/-- Energy and spatial current contract with (1, −dT).
    The induced volume factor is included. -/
def slope (T : R) (v : Point) := ∑ i, v i • chart.d i T
def face (T : R) (d : ℝ) (v : Point) : R := d • (1:R) - slope T v

theorem slope_rule (T f : R) (v : Point) :
    avg (slope T v * f) = ∑ i, v i * avg (chart.d i T * f) := by
  simp only [slope,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]

theorem face_rule (T f : R) (d : ℝ) (v : Point) :
    avg (face T d v * f) = d * avg f - avg (slope T v * f) := by
  rw [face,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul]

def radial (p : Lattice) (v : Point) := ∑ i, (p i:ℝ) * v i

theorem cancel (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (v : Point) :
    w * avg (slope T v * C T w p r) = radial p v * avg (C T w p r) := by
  rw [slope_rule,radial,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := stokes i (S T w p r)
  rw [d_S,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [mul_left_comm,sub_eq_zero.mp h]
  ring

theorem resonance (T : R) (p : Lattice) (r : ℝ) (v : Point) :
    avg (slope T v * C T 0 p r) = -radial p v * avg (T * S T 0 p r) := by
  rw [slope_rule,neg_mul,radial,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := stokes i (T * C T 0 p r)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (C ..),map_add,d_C,zero_smul,
    sub_zero,mul_smul_comm,map_smul,smul_eq_mul,add_comm] at h
  rw [eq_neg_of_add_eq_zero_left h]
  ring

theorem still (T : R) (p : Lattice) (r : ℝ) :
    avg (C T 0 p r) = if p = 0 then Real.cos r else 0 := by
  have h : C T 0 p r = LocalHessian.cosine p (-r) := by
    apply eval_ext
    intro x
    rw [C_eval,LocalHessian.cosine_eval,arg,← Real.cos_neg (LocalHessian.phase p x + -r)]
    congr 1
    ring
  rw [h,LatticeTT.mean_cosine,Real.cos_neg]

#print axioms slope_rule
#print axioms face_rule
#print axioms cancel
#print axioms resonance
#print axioms still

end ADM.Slice.GraphFlux
