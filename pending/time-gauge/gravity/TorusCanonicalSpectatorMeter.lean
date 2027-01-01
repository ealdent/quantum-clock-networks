import TorusCanonicalSpectatorBase
import TorusCanonicalOverlay

/-! # Exact cancellation of the clock displacement at every epoch -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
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

/-- The ordered pair uses equal strengths with opposite signs. -/
def pairKick (q : Profile δ') (d : Slot) (y : X) (l η : ℝ) : Device :=
  localUnitary q d l η 0 * localUnitary q d (-l) η y

/-- Imaginary quadrature of the ordered pair. -/
def meter (q : Profile δ') (d : Slot) (y : X) (l : ℝ) : Device :=
  (-Complex.I/2) • (pairKick q d y l 0 - star (pairKick q d y l 0))

theorem kick_unitary (q : Profile δ') (d : Slot) (y : X) (l η : ℝ) :
    pairKick q d y l η ∈ unitary Device :=
  (unitary Device).mul_mem (Fock.Pulse.localUnitary_mem q d l η 0)
    (Fock.Pulse.localUnitary_mem q d (-l) η y)

theorem meter_self (q : Profile δ') (d : Slot) (y : X) (l : ℝ) :
    IsSelfAdjoint (meter q d y l) := by
  unfold IsSelfAdjoint meter
  rw [star_smul,star_sub (pairKick q d y l 0) _,star_star (pairKick q d y l 0),Complex.star_def,map_div₀,map_neg,
    Complex.conj_I,neg_neg,map_ofNat,neg_div,
    neg_smul (Complex.I/2) (pairKick q d y l 0 - star (pairKick q d y l 0)),
    ← smul_neg,neg_sub]

theorem meter_norm (q : Profile δ') (d : Slot) (y : X) (l : ℝ) :
    ‖meter q d y l‖ ≤ 1 := by
  have hk : ‖pairKick q d y l 0‖ ≤ 1 :=
    (norm_mul_le (localUnitary q d l 0 0) (localUnitary q d (-l) 0 y)).trans ((mul_le_mul (Fock.Pulse.U_norm_le (packet_sum q d 0 0)
      (packet_zero q d 0 0) l) (Fock.Pulse.U_norm_le (packet_sum q d 0 y)
      (packet_zero q d 0 y) (-l)) (norm_nonneg (localUnitary q d (-l) 0 y)) zero_le_one).trans_eq (one_mul _))
  have hh : ‖pairKick q d y l 0 - star (pairKick q d y l 0)‖ ≤ 2 := by
    refine (norm_sub_le (pairKick q d y l 0) (star (pairKick q d y l 0))).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
    linarith only [hk]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [meter,ContinuousLinearMap.smul_apply,norm_smul,norm_div,norm_neg,
    Complex.norm_I,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((pairKick q d y l 0 - star (pairKick q d y l 0)).le_of_opNorm_le
    hh v) (by positivity)).trans_eq (by ring)

theorem kick_shift (q : Profile δ') (d : Slot) (y : X) (l η : ℝ) :
    Fock.flow (-η) * pairKick q d y l 0 * Fock.flow η = pairKick q d y l η := by
  have undo : Fock.flow η * Fock.flow (-η) = 1 := by
    rw [← Fock.flow_law.add,add_neg_cancel,Fock.flow_law.zero]
  have a := localUnitary_shift q d l 0 η 0
  have b' := localUnitary_shift q d (-l) 0 η y
  rw [zero_add] at a b'
  rw [pairKick,pairKick,← a,← b']
  simp only [mul_assoc]
  rw [← mul_assoc (Fock.flow η) (Fock.flow (-η)),undo,one_mul]

theorem meter_mean (q : Profile δ') (d : Slot) (y : X) (l η : ℝ) (x : Fock.Space) :
    mean (Fock.flow η x) (meter q d y l) = (⟪x,pairKick q d y l η x⟫_ℂ).im := by
  have hc (T : Device) (v : Fock.Space) :
      ⟪v,star T v⟫_ℂ = conj ⟪v,T v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  have eq : ⟪Fock.flow η x,pairKick q d y l 0 (Fock.flow η x)⟫_ℂ = ⟪x,pairKick q d y l η x⟫_ℂ := by
    rw [← Fock.flow_law.inner (-η) (Fock.flow η x),← kick_shift q d y l η,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (Fock.flow (-η)) (Fock.flow η),← Fock.flow_law.add,
      neg_add_cancel,Fock.flow_law.zero,ContinuousLinearMap.one_apply]
  rw [mean_eq,meter,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right,hc,eq]
  generalize ⟪x,pairKick q d y l η x⟫_ℂ = z
  norm_num [Complex.mul_re,Complex.div_re,Complex.div_im]
  ring

/-- The translated word commutes with the full displacement, before taking a
matrix element and without any small-coupling limit. -/
theorem commutes {S : Scan p b} {y : X} (hy : SilentShift S y) (q : Profile δ')
    (d : Slot) (l R η : ℝ) :
    Commute (pairKick q d y l η) (U S.driver S.summable_driver S.driver_zero R) := by
  let a := packet q d η 0
  let a' := packet q d η y
  let D := U S.driver S.summable_driver S.driver_zero R
  let z := ∑' k, conj (a k) * S.driver k
  have h₁ := Fock.skew_sum (packet_sum q d η 0) S.summable_driver
  have h₂ : HasSum (fun k => conj (a' k) * S.driver k - conj (S.driver k) * a' k)
      (z - conj z) := by
    refine h₁.congr_fun fun k => ?_
    by_cases h : S.driver k = 0
    · simp [h]
    have hk : angle k.1 y = 0 := by
      by_cases h₁ : k = S.first.mode
      · rw [h₁]; exact hy.1
      by_cases h₂ : k = S.second.mode
      · rw [h₂]; exact hy.2
      exact (h (by simp [Scan.driver,h₁,h₂])).elim
    simp only [a',packet,hk,show angle k.1 0 = 0 by simp [angle]]
  have left := Fock.Pulse.exchange_sum (packet_sum q d η 0) (packet_zero q d η 0)
    S.summable_driver S.driver_zero h₁ l R
  have right := Fock.Pulse.exchange_sum (packet_sum q d η y) (packet_zero q d η y)
    S.summable_driver S.driver_zero h₂ (-l) R
  refine ContinuousLinearMap.ext fun x => ?_
  have l' : localUnitary q d l η 0 (D (localUnitary q d (-l) η y x)) =
      Complex.exp (-(l:ℂ) * R * (z - conj z)) •
        D (localUnitary q d l η 0 (localUnitary q d (-l) η y x)) :=
    DFunLike.congr_fun left _
  have r' : localUnitary q d (-l) η y (D x) =
      Complex.exp (-((-l:ℝ):ℂ) * R * (z - conj z)) • D (localUnitary q d (-l) η y x) :=
    DFunLike.congr_fun right x
  change localUnitary q d l η 0 (localUnitary q d (-l) η y (D x)) =
      D (localUnitary q d l η 0 (localUnitary q d (-l) η y x))
  rw [r',map_smul,l',smul_smul,← Complex.exp_add,Complex.ofReal_neg,neg_neg,neg_mul,neg_mul,
    add_neg_cancel,Complex.exp_zero,one_smul]

/-- The signal is insensitive to the clock displacement on every input. -/
theorem independent {S : Scan p b} {y : X} (hy : SilentShift S y) (q : Profile δ')
    (d : Slot) (l : ℝ) : S.Blind (meter q d y l) := by
  intro R η x
  rw [Scan.write,meter_mean,meter_mean,← ContinuousLinearMap.mul_apply,(commutes hy q d l R η).eq,
    ContinuousLinearMap.mul_apply,Fock.Pulse.U_inner]

#print axioms kick_unitary
#print axioms meter_self
#print axioms meter_norm
#print axioms kick_shift
#print axioms meter_mean
#print axioms commutes
#print axioms independent

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
