import SliceContinuousWeightedBase

/-! # Positivity and order of weighted operator variances -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

namespace Readout
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

theorem weighted_form (f h : C(Ω,ℝ)) (x : E) :
    (⟪x,D.weighted f h x⟫_ℂ).re = D.variance f h x (D.avg f x) := by
  have hs (y : E) : ⟪x,D.avg f y⟫_ℂ = ⟪D.avg f x,y⟫_ℂ :=
    ((D.self f).isSymmetric x y).symm
  simp only [weighted,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_sub_right,Complex.add_re,
    Complex.sub_re,hs,mul_comm f h]
  change D.form (h*f*f) x x - D.form (h*f) (D.avg f x) x -
    D.form (h*f) x (D.avg f x) + D.form h (D.avg f x) (D.avg f x) = _
  rw [form_symm D (h*f) (D.avg f x),variance]
  ring

theorem weighted_pos (f h : C(Ω,ℝ)) (hh : ∀ w, 0 ≤ h w) (x : E) :
    0 ≤ (⟪x,D.weighted f h x⟫_ℂ).re := by
  rw [weighted_form]
  exact D.variance_nonneg f h hh x (D.avg f x)

theorem weighted_sub (f h k : C(Ω,ℝ)) :
    D.weighted f (h-k) = D.weighted f h - D.weighted f k := by
  simp only [weighted,sub_mul,mul_sub,map_sub]
  abel

theorem weighted_smul (f h : C(Ω,ℝ)) (r : ℝ) :
    D.weighted f (r • h) = r • D.weighted f h := by
  simp only [weighted,smul_mul_assoc,mul_smul_comm,map_smul,smul_sub,smul_add]

theorem weighted_mono (f : C(Ω,ℝ)) {h k : C(Ω,ℝ)} (hh : ∀ w, h w ≤ k w) (x : E) :
    (⟪x,D.weighted f h x⟫_ℂ).re ≤ (⟪x,D.weighted f k x⟫_ℂ).re := by
  have hp := D.weighted_pos f (k-h) (fun w => sub_nonneg.mpr (hh w)) x
  rwa [weighted_sub,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,
    sub_nonneg] at hp

theorem weighted_cap (f h : C(Ω,ℝ)) {R : ℝ} (hr : ∀ w, h w ≤ R) (x : E) :
    (⟪x,D.weighted f h x⟫_ℂ).re ≤ R * (⟪x,D.defect f f x⟫_ℂ).re := by
  have hR (w : Ω) : h w ≤ (R • (1 : C(Ω,ℝ))) w := by
    change h w ≤ R * 1
    simpa using hr w
  have he := D.weighted_mono f hR x
  rwa [weighted_smul,weighted_one,ContinuousLinearMap.smul_apply,inner_smul_right_eq_smul,
    Complex.smul_re,smul_eq_mul] at he

#print axioms weighted_pos
#print axioms weighted_mono
#print axioms weighted_cap
end Readout
end ADM.Slice.ContinuousMeter
