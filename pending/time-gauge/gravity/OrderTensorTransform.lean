import OrderTensorFree

/-! # The massless comparison normal after both metric phases -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

def compareOp (c : ℝ) (N : R) : Op :=
  lin c N + pairOp c N + crossOp c N + gravK N

theorem convert_translate (A : Op) (s r : ℂ) (a : L) :
    translate A (s • mult a) r = tilt (r*s) a A := by
  simp only [translate,tilt,right_smul,left_smul,smul_smul]
  module

theorem free_frame (B : Theory) (N : R) :
    Compares (B.op N)
      (translate (tilted B.c N + M (HJ.curvature N)) (M (HJ.correction B.c 0)) Complex.I) := by
  have h := (free_normal B N).twist (good (ShiftsScalar.metric volume_geom) (.inl rfl))
    (Complex.I * B.c)
  have hx : translate (H (Interaction.const 0) B.Λ N) (mult metric.v) (Complex.I * B.c) =
      tilted B.c N + M (HJ.curvature N) := (tilted_eq B.c N B.Λ B.branch).symm
  rw [hx] at h
  have g := (h.twist (phase_comparison B) Complex.I).twist
    (drop square_degree le_rfl) (exponentH B.c B.m)
  rw [convert_translate] at g
  have e (A : Op) (r : ℂ) : translate A 0 r = A := by
    simp only [translate,right_zero,smul_zero,add_zero]
  rw [e] at g
  exact g

theorem double (N : R) (a b : Integrated) :
    br (br (gravK N) (M a)) (M b) = (-2:ℂ) • M (pairAt N a b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  rw [M_label,M_label,pairAt_label,M_label,gravK_double]

theorem labels_commute (a b : Integrated) : br (M a) (M b) = 0 :=
  sub_eq_zero.mpr (M_comm _ _)

theorem volume_cross (c : ℝ) (N : R) (hc : c ≠ 0) :
    Complex.I • br (lin c N) (M (HJ.correction c 0)) = -M (HJ.curvature N) := by
  have e : HJ.curvature N + (2*c) • pairAt N volume (HJ.correction c 0) = 0 :=
    system.first c hc N
  have t := congrArg M (eq_neg_of_add_eq_zero_left e)
  rw [map_neg,map_smul] at t
  have cast (r : ℝ) (A : Op) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul, mul_one], smul_one_smul]
  rw [lin,show mult metric.v = M volume from (M_label _).symm,left_smul,double,
    t,show ∀ A : Op, - -A = A by intro; module,cast,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul,smul_smul]
  congr 1
  linear_combination (-2*(c:ℂ)) * Complex.I_sq

#print axioms free_frame
#print axioms double
#print axioms volume_cross

end TensorSeries
end Order

end ADM.Quantum.Response
