import TorusCanonicalModeValue

/-! # Both bounded quadratures of a local clock-independent test -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

def realMeter (q : Profile δ') (d : Slot) (y : X) (l : ℝ) : Device :=
  (1/2:ℂ) • (pairKick q d y l 0 + star (pairKick q d y l 0))

theorem real_self (q : Profile δ') (d : Slot) (y : X) (l : ℝ) :
    IsSelfAdjoint (realMeter q d y l) := by
  unfold IsSelfAdjoint realMeter
  rw [star_smul,star_add (pairKick q d y l 0) _,star_star (pairKick q d y l 0),
    Complex.star_def,map_div₀,map_one,map_ofNat,add_comm]

theorem real_norm (q : Profile δ') (d : Slot) (y : X) (l : ℝ) :
    ‖realMeter q d y l‖ ≤ 1 := by
  have hv (v : Fock.Space) : ‖pairKick q d y l 0 v‖ = ‖v‖ := by
    rw [pairKick,ContinuousLinearMap.mul_apply,localUnitary,localUnitary,U_norm,U_norm]
  have hh : ‖pairKick q d y l 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by rw [hv,one_mul])
  have ht : ‖pairKick q d y l 0 + star (pairKick q d y l 0)‖ ≤ 2 := by
    refine (norm_add_le (pairKick q d y l 0) (star (pairKick q d y l 0))).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [realMeter,ContinuousLinearMap.smul_apply,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left
    ((pairKick q d y l 0 + star (pairKick q d y l 0)).le_of_opNorm_le ht v)
    (by positivity)).trans_eq (by ring)

theorem real_mean (q : Profile δ') (d : Slot) (y : X) (l η : ℝ) (x : Fock.Space) :
    mean (Fock.flow η x) (realMeter q d y l) = (⟪x,pairKick q d y l η x⟫_ℂ).re := by
  have hc (T : Device) (v : Fock.Space) :
      ⟪v,star T v⟫_ℂ = conj ⟪v,T v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  have eq : ⟪Fock.flow η x,pairKick q d y l 0 (Fock.flow η x)⟫_ℂ = ⟪x,pairKick q d y l η x⟫_ℂ := by
    rw [← Fock.flow_law.inner (-η) (Fock.flow η x),← kick_shift q d y l η,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (Fock.flow (-η)) (Fock.flow η),← Fock.flow_law.add,
      neg_add_cancel,Fock.flow_law.zero,ContinuousLinearMap.one_apply]
  rw [mean_eq,realMeter,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    inner_smul_right,inner_add_right,hc,eq]
  generalize ⟪x,pairKick q d y l η x⟫_ℂ = z
  norm_num [Complex.mul_re,Complex.div_re,Complex.div_im]
  ring

theorem real_blind {S : Scan p b} {y : X} (hy : SilentShift S y) (q : Profile δ')
    (d : Slot) (l : ℝ) : S.Blind (realMeter q d y l) := by
  intro R η x
  rw [Scan.write,real_mean,real_mean,← ContinuousLinearMap.mul_apply,(commutes hy q d l R η).eq,
    ContinuousLinearMap.mul_apply,Fock.Pulse.U_inner]


#print axioms real_self
#print axioms real_norm
#print axioms real_mean
#print axioms real_blind

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
