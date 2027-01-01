import TorusSharpGenerator

/-! # Strong dynamics of both unbounded canonical shears under the full clock Hamiltonian -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)


private theorem q_scalar (hh : 0 < h) :
    (-(-Complex.I * ((h⁻¹:ℝ):ℂ)) * (-Complex.I / 2)) * (Real.sqrt h:ℂ) =
      (positionScale ρ h:ℂ)⁻¹ * ((Real.sqrt 2 / ρ.val / 2:ℝ):ℂ) := by
  have he : -(-Complex.I * ((h⁻¹:ℝ):ℂ)) * (-Complex.I / 2) = ((h⁻¹:ℝ):ℂ)/2 := by
    linear_combination -(((h⁻¹:ℝ):ℂ)/2) * Complex.I_sq
  rw [he]
  norm_cast
  have hn := ρ.property.ne'
  have hp := (Real.sqrt_pos.mpr hh).ne'
  have hs := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
  unfold positionScale
  field_simp
  nlinarith only [Real.sq_sqrt hh.le]

private theorem p_scalar (hh : 0 < h) :
    (-(-Complex.I * ((h⁻¹:ℝ):ℂ)) * (Complex.I * (h:ℂ))) * (Real.sqrt h:ℂ) =
      (((positionScale ρ h)⁻¹:ℝ):ℂ)⁻¹ * ((-(Real.sqrt 2 * ρ.val / 2):ℝ):ℂ) := by
  have he : -(-Complex.I * ((h⁻¹:ℝ):ℂ)) * (Complex.I * (h:ℂ)) = -1 := by
    rw [Complex.ofReal_inv,neg_mul Complex.I,neg_neg,mul_mul_mul_comm,Complex.I_mul_I,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'),mul_one]
  rw [he,neg_one_mul,← Complex.ofReal_neg,← Complex.ofReal_inv,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hn := ρ.property.ne'
  unfold positionScale
  rw [inv_inv]
  have hp := (Real.sqrt_pos.mpr hh).ne'
  field_simp
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem evolves_Q (hh : 0 < h) (i : Fin 5) :
    Evolves (path β ρ w h) h⁻¹ (Q i) (positionScale ρ h)
      (rate (velocityQ β ρ w i) h) := by
  refine ⟨(scale_pos ρ hh).ne',Q_sym i,rate_continuous (velocityQ_time _ _ _ _) h,?_⟩
  intro t v hv
  have hs := graph_Q (Q_maximal i) (slot_derivative β ρ w hh i Complex.I t)
    (-Complex.I * ((h⁻¹:ℝ):ℂ)) v hv
  rw [Detector.scale_act,ContinuousLinearMap.smul_apply,smul_smul,q_scalar ρ hh] at hs
  unfold velocityQ
  rw [rate_scale,ContinuousLinearMap.smul_apply,smul_smul]
  exact hs

theorem evolves_P (hh : 0 < h) (i : Fin 5) :
    Evolves (path β ρ w h) h⁻¹ (P h i) (positionScale ρ h)⁻¹
      (rate (velocityP β ρ w i) h) := by
  refine ⟨inv_ne_zero (scale_pos ρ hh).ne',P_sym h i,rate_continuous (velocityP_time _ _ _ _) h,?_⟩
  intro t v hv
  have hs := graph_P (P_maximal h i) (slot_derivative β ρ w hh i 1 t)
    (-Complex.I * ((h⁻¹:ℝ):ℂ)) v hv
  rw [Detector.scale_act,ContinuousLinearMap.smul_apply,smul_smul,p_scalar ρ hh] at hs
  unfold velocityP
  rw [rate_scale,ContinuousLinearMap.smul_apply,smul_smul]
  exact hs

#print axioms evolves_Q
#print axioms evolves_P

end ADM.Quantum.Sharp.Free
