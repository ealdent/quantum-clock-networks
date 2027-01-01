import TorusCanonicalOutcomes

/-! # An unconditional positive probability floor at all eight scan outcomes -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open Smear (Profile)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
open HJ.Flow (hubble)
open Measurement (epoch)
open Pair.Sample (ev yes no ev_real)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a ε δ : ℝ} {u : Atlas s c} {b : Slot} {p : Profile δ}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
variable (P : Apparatus ρ w D) (S : Scan p b)

theorem Scan.operator_margin (h : ℝ) (i : Fin 4) :
    ‖S.operator P h i‖ ≤ 1 - (rangeBound p b)⁻¹ := by
  have hp := range_pos p b
  unfold Scan.operator
  have hn : ‖(P.fixed h (Fock.Bounded.meter 2 p b 0 (S.site i))).val‖ ≤ rangeBound p b - 1 := by
    rw [rangeBound,add_sub_cancel_right]
    exact (P.fixed_norm h _).trans (Fock.Bounded.meter_uniform ..)
  have hB : 0 ≤ rangeBound p b - 1 := by
    rw [rangeBound,add_sub_cancel_right]
    unfold Fock.Bounded.meterBound
    positivity
  have he : (rangeBound p b)⁻¹ * (rangeBound p b - 1) = 1 - (rangeBound p b)⁻¹ := by
    rw [mul_sub,inv_mul_cancel₀ hp.ne',mul_one]
  rw [← he]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hp.le) hB)
  intro x
  rw [ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hn x)
    (inv_nonneg.mpr hp.le)

theorem Scan.ev_operator (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (i : Fin 4) :
    ev (P.launched h β t (Measurement.align s c S.input)) (S.operator P h i) =
      (rangeBound p b)⁻¹ * S.actual P.measurement h β t i := by
  rw [Scan.operator,← Complex.ofReal_inv,ev_real,Apparatus.launched,ev_push]
  rfl

theorem Scan.outcome_formula (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (i : Fin 4) (k : Fin 2) :
    S.outcome P h β t (label (i,k)) =
      (1 + (if k = 0 then 1 else -1) * ((rangeBound p b)⁻¹ * S.actual P.measurement h β t i))/8 := by
  rw [Scan.outcome,Scan.effects,eight,label.symm_apply_apply,coin,ev_real,side]
  dsimp only
  split_ifs <;> simp only [yes,no,ev_real,map_add,map_sub,Pair.Sample.ev_one,
    P.launched_norm,LinearIsometry.norm_map,S.unit,one_pow,S.ev_operator] <;> ring

theorem Scan.outcome_floor (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (j : Fin 8) :
    (8 * rangeBound p b)⁻¹ ≤ S.outcome P h β t j := by
  obtain ⟨⟨i,k⟩,rfl⟩ := label.surjective j
  let x := P.launched h β t (Measurement.align s c S.input)
  have hx : ‖x‖ = 1 := by unfold x; rw [P.launched_norm,LinearIsometry.norm_map,S.unit]
  have hb : |ev x (S.operator P h i)| ≤ 1 - (rangeBound p b)⁻¹ := by
    rw [Pair.Sample.ev_eq]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,one_mul]
    exact ((S.operator P h i).le_opNorm x).trans (by rw [hx,mul_one]; exact S.operator_margin P h i)
  rw [S.outcome_formula,← S.ev_operator,mul_inv_rev]
  change (rangeBound p b)⁻¹ * 8⁻¹ ≤ (1 + (if k = 0 then 1 else -1) * ev x (S.operator P h i))/8
  split_ifs <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem Scan.outcome_gap (h : ℝ) (β : ScaleTT.Frame) (t r : Reading a) (i : Fin 4) (k : Fin 2) :
    |S.outcome P h β t (label (i,k)) - S.outcome P h β r (label (i,k))| =
      (8 * rangeBound p b)⁻¹ * |S.actual P.measurement h β t i - S.actual P.measurement h β r i| := by
  rw [S.outcome_formula,S.outcome_formula,← sub_div,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
    abs_div,abs_mul,abs_mul,abs_inv,abs_of_pos (range_pos _ _),abs_of_pos (by norm_num : (0:ℝ)<8),
    mul_inv_rev]
  split_ifs <;> norm_num <;> ring

#print axioms Scan.outcome_formula
#print axioms Scan.outcome_floor
#print axioms Scan.outcome_gap

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
