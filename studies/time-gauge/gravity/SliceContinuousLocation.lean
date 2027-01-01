import SliceContinuousCovariance
import SliceAccuracyRoundRoot

/-! # Locating the spectrum of a quantum reading -/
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

theorem Readout.bound {r : ℝ} (hr : 0 ≤ r) (hf : ∀ ξ, |f ξ| ≤ r) : ‖D.avg f‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  have hv : ∀ ξ, (f*f) ξ ≤ (r^2 • (1 : C(Ω,ℝ))) ξ := by
    intro ξ
    simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,← sq]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf ξ) 2
  have ht := (D.kadison f x).trans (D.value_mono hv x)
  rw [D.value_smul,Readout.value,D.one,ContinuousLinearMap.one_apply,
    show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x,← mul_pow] at ht
  exact le_of_sq_le_sq ht (by positivity)

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (Op E) where

theorem Readout.location (hab : a ≤ b) (hf : ∀ ξ, f ξ ∈ Icc a b) :
    spectrum ℝ (D.avg f) ⊆ Icc a b := by
  let c := (a + b) / 2
  have hr : 0 ≤ (b-a)/2 := by linarith
  have h := D.bound (f:=shift f c) hr (fun ξ => by
    rw [ContinuousMeter.shift_apply,abs_le]
    have hx := hf ξ
    dsimp only [c]
    constructor <;> linarith only [hx.1,hx.2])
  intro x hx
  have hb : |x-c| ≤ ‖D.avg (shift f c)‖ := by
    have hv := norm_apply_le_norm_cfc (fun t : ℝ => t-c) (D.avg f) hx
      (by fun_prop) (D.self f)
    rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop),cfc_id' ℝ _ (D.self f),
      cfc_const c _ (D.self f),Real.norm_eq_abs] at hv
    rw [shift,map_sub,map_smul,D.one]
    simpa only [Algebra.algebraMap_eq_smul_one] using hv
  have he := abs_le.mp (hb.trans h)
  dsimp only [c] at he
  exact ⟨by linarith,by linarith⟩
#print axioms Readout.bound
#print axioms Readout.location

end ContinuousMeter

end ADM.Slice
