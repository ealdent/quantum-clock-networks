import GowdyVolumeAccelBase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Static and exponentially weighted terms -/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp Filter Real
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Expansion (A : Model E) where
  drift : E →L[ℂ] E
  base : E →L[ℂ] E
  weight : E →L[ℂ] E
  drift_eq : ∀ b, A.P b = drift
  split : ∀ b, A.C b = base + Real.exp b ^ 2 • weight

variable {A : Model E} (S : Expansion A)

namespace Expansion

theorem drift_sa : IsSelfAdjoint S.drift := S.drift_eq 0 ▸ A.P_sa 0

theorem derivative (b : ℝ) :
    HasDerivAt A.C ((2 * Real.exp b ^ 2) • S.weight) b := by
  rw [funext S.split]
  refine ((hasDerivAt_const b S.base).add
    (((Real.hasDerivAt_exp b).pow 2).smul_const S.weight)).congr_deriv ?_
  rw [zero_add]
  congr 1
  norm_num
  ring

theorem limit : Tendsto A.C atBot (𝓝 S.base) := by
  rw [funext S.split]
  have h := (tendsto_const_nhds (x := S.base)).add
    ((Real.tendsto_exp_atBot.pow 2).smul (tendsto_const_nhds (x := S.weight)))
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero] using h

theorem base_sa : IsSelfAdjoint S.base := by
  apply tendsto_nhds_unique S.limit.star
  exact S.limit.congr' (Eventually.of_forall fun b => (A.C_sa b).symm)

theorem weight_sa : IsSelfAdjoint S.weight := by
  have he := S.split 0
  rw [Real.exp_zero,one_pow,one_smul] at he
  have hw : S.weight = A.C 0 - S.base := by rw [he,add_sub_cancel_left]
  rw [hw]
  exact (A.C_sa 0).sub S.base_sa

def initial := bracket S.drift S.base

theorem initial_sa : IsSelfAdjoint S.initial := bracket_sa S.drift_sa S.base_sa

theorem numerator_eq (b : ℝ) :
    numerator A b = S.initial + (Real.exp b)^2 • ((2:ℝ) • S.weight + bracket S.drift S.weight) := by
  rw [numerator,(S.derivative b).deriv,S.drift_eq,S.split,initial,bracket,bracket,bracket,
    mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_sub_add_comm,← smul_sub,smul_add,
    smul_comm Complex.I,smul_add]
  rw [mul_comm 2,← smul_smul]
  abel

include S in
theorem numerator_sa (b : ℝ) : IsSelfAdjoint (numerator A b) := by
  rw [numerator,(S.derivative b).deriv]
  exact (IsSelfAdjoint.smul (show IsSelfAdjoint (2 * Real.exp b ^ 2) from rfl) S.weight_sa).add
    (bracket_sa (A.P_sa b) (A.C_sa b))

theorem acceleration_limit (x : E) :
    Tendsto (fun b => mean (numerator A b) x) atBot (𝓝 (mean S.initial x)) := by
  simp_rw [S.numerator_eq,mean_add,mean_scale]
  exact (tendsto_const_nhds (x := mean S.initial x)).add
    ((Real.tendsto_exp_atBot.pow 2).mul (tendsto_const_nhds (x :=
      mean ((2:ℝ) • S.weight + bracket S.drift S.weight) x))) |>
    fun h => by simpa using h

end Expansion


#print axioms Expansion
#print axioms Expansion.drift_sa
#print axioms Expansion.derivative
#print axioms Expansion.limit
#print axioms Expansion.base_sa
#print axioms Expansion.weight_sa
#print axioms Expansion.initial
#print axioms Expansion.initial_sa
#print axioms Expansion.numerator_eq
#print axioms Expansion.numerator_sa
#print axioms Expansion.acceleration_limit
end ADM.Gowdy.VolumeAccel
