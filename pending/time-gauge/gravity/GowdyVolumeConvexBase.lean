import GowdyVolumeAccelExpansion

/-! # Positive interactions without a momentum drift

Both the static operator T and the exponential coefficient V are
positive semidefinite. They need not commute.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}


structure Split (A : Model E) (T V : E →L[ℂ] E) : Prop where
  P : ∀ b, A.P b = 0
  C : ∀ b, A.C b = T + Real.exp b ^ 2 • V
  T_sa : IsSelfAdjoint T
  V_sa : IsSelfAdjoint V
  T_pos : ∀ x, 0 ≤ (⟪x,T x⟫_ℂ).re
  V_pos : ∀ x, 0 ≤ (⟪x,V x⟫_ℂ).re

def Split.expansion (h : Split A T V) : Expansion A where
  drift := 0
  base := T
  weight := V
  drift_eq := h.P
  split := h.C

theorem Split.numerator_eq (h : Split A T V) (b : ℝ) :
    numerator A b = (2 * Real.exp (2*b)) • V := by
  rw [numerator,(h.expansion.derivative b).deriv,h.P,bracket,zero_mul,mul_zero,sub_zero,
    smul_zero,add_zero,two_mul b,Real.exp_add,← sq]
  rfl

theorem Split.numerator_mean (h : Split A T V) (b : ℝ) (x : E) :
    mean (numerator A b) x = 2 * Real.exp (2*b) * mean V x := by
  rw [h.numerator_eq,mean_scale]

theorem Split.numerator_nonneg (h : Split A T V) (b : ℝ) (x : E) :
    0 ≤ mean (numerator A b) x := by
  rw [h.numerator_mean]
  exact mul_nonneg (by positivity) (h.V_pos x)

#print axioms Split
#print axioms Split.P
#print axioms Split.C
#print axioms Split.T_sa
#print axioms Split.V_sa
#print axioms Split.T_pos
#print axioms Split.V_pos
#print axioms Split.expansion
#print axioms Split.numerator_eq
#print axioms Split.numerator_mean
#print axioms Split.numerator_nonneg

end ADM.Gowdy.VolumeConvex
