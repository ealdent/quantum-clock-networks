import SliceContinuousMeter

/-! # Centering a continuous quantum measurement -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

def shift (f : C(Ω,ℝ)) (t : ℝ) : C(Ω,ℝ) := f - t • (1 : C(Ω,ℝ))

omit [CompactSpace Ω] in
theorem shift_apply (t : ℝ) (ξ : Ω) : shift f t ξ = f ξ - t := by
  simp [shift]

theorem Readout.shift_apply (f : C(Ω,ℝ)) (t : ℝ) (x : E) :
    D.avg (shift f t) x = D.avg f x - (t:ℂ) • x := by
  simp only [shift,map_sub,map_smul,D.one,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,Complex.coe_smul]

theorem Readout.cov_shift (f g : C(Ω,ℝ)) (t u : ℝ) :
    D.defect (shift f t) (shift g u) = D.defect f g := by
  simp only [Readout.defect,shift,map_sub,map_smul,D.one,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

def Readout.value (f : C(Ω,ℝ)) (x : E) : ℝ := (⟪x,D.avg f x⟫_ℂ).re

theorem Readout.value_mono (h : ∀ ξ, f ξ ≤ g ξ) (x : E) : D.value f x ≤ D.value g x := by
  have h₀ := D.pos (g-f) (fun ξ => sub_nonneg.mpr (h ξ)) x
  rw [map_sub,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at h₀
  exact sub_nonneg.mp h₀

theorem Readout.value_smul (c : ℝ) (g : C(Ω,ℝ)) (x : E) :
    D.value (c • g) x = c * D.value g x := by
  simp only [Readout.value,map_smul,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Readout.cov_form (f g : C(Ω,ℝ)) (x : E) :
    (⟪x,D.defect f g x⟫_ℂ).re =
    D.value (f*g) x - (⟪D.avg f x,D.avg g x⟫_ℂ).re := by
  have hs (y : E) : ⟪D.avg f x,y⟫_ℂ = ⟪x,D.avg f y⟫_ℂ := (D.self f).isSymmetric _ _
  rw [Readout.defect,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    inner_sub_right,Complex.sub_re,hs]
  rfl
#print axioms shift_apply
#print axioms Readout.shift_apply
#print axioms Readout.cov_shift
#print axioms Readout.value_mono
#print axioms Readout.value_smul
#print axioms Readout.cov_form

end ContinuousMeter

end ADM.Slice
