import SliceContinuousLocation

/-! # A local variance estimate along a calibrated monotone curve -/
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

/-- A point on the calibration curve over every candidate spectral
value. The scale of g absorbs the lower slope bound. -/
def Tracks (f g : C(Ω,ℝ)) (a b L : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ u : ℝ, ∀ ξ, (f ξ - t)^2 ≤ (f ξ - t) * (g ξ - u) ∧
    (g ξ - u)^2 ≤ L^2 * (f ξ - t)^2

theorem Readout.variance_form (f : C(Ω,ℝ)) (x : E) :
    (⟪x,D.defect f f x⟫_ℂ).re = D.value (f*f) x - ‖D.avg f x‖^2 := by
  rw [D.cov_form]
  exact congrArg (fun r => D.value (f*f) x - r)
    (inner_self_eq_norm_sq (𝕜:=ℂ) (D.avg f x))

theorem Readout.variance_self (f : C(Ω,ℝ)) : IsSelfAdjoint (D.defect f f) := by
  rw [IsSelfAdjoint,Readout.defect,star_sub,star_mul,(D.self _).star_eq,(D.self _).star_eq]

theorem Readout.variance_pos (f : C(Ω,ℝ)) (x : E) :
    0 ≤ (⟪x,D.defect f f x⟫_ℂ).re := by
  rw [D.variance_form]
  exact sub_nonneg.mpr (D.kadison f x)

theorem Readout.local_energy (hε : ‖D.defect f g‖ ≤ ε)
    (h₁ : ∀ ξ, (f ξ)^2 ≤ f ξ * g ξ) (h₂ : ∀ ξ, (g ξ)^2 ≤ L^2 * (f ξ)^2)
    (x : E) :
    D.value (f*f) x ≤ L^2 * ‖D.avg f x‖^2 + 2*ε * ‖x‖^2 := by
  have hq : D.value (f*f) x ≤ D.value (f*g) x :=
    D.value_mono (fun ξ => by simpa only [sq] using h₁ ξ) x
  have hr : D.value (g*g) x ≤ D.value (L^2 • (f*f)) x := by
    apply D.value_mono
    intro ξ
    simpa only [sq,ContinuousMap.smul_apply,smul_eq_mul] using h₂ ξ
  rw [D.value_smul] at hr
  have hp := (D.kadison g x).trans hr
  have hv : 0 ≤ D.value (f*f) x := (sq_nonneg _).trans (D.kadison f x)
  have hu : ‖D.avg g x‖ ≤ |L| * Real.sqrt (D.value (f*f) x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hv,sq_abs]
  have hfg := ((Complex.re_le_norm ⟪D.avg f x,D.avg g x⟫_ℂ).trans
    (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have hc : (⟪x,D.defect f g x⟫_ℂ).re ≤ ε * ‖x‖^2 := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    rw [sq,← mul_assoc,mul_comm ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((D.defect f g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _))) (norm_nonneg _)
  rw [D.cov_form] at hc
  have hs := sq_nonneg (|L| * ‖D.avg f x‖ - Real.sqrt (D.value (f*f) x))
  rw [sub_sq,mul_pow,sq_abs,Real.sq_sqrt hv] at hs
  linarith only [hs,hfg,hc,hq]
#print axioms Readout.variance_form
#print axioms Readout.variance_self
#print axioms Readout.variance_pos
#print axioms Readout.local_energy

end ContinuousMeter

end ADM.Slice
