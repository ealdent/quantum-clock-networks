import SliceContinuousMeterBase
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Positive normalized real states and pointwise compactness -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A state on the real operator space, tested on all nonnegative real
quadratic forms. The norm bound follows from positivity. -/
structure State (φ : Op E → ℝ) : Prop where
  add : ∀ U V : Op E, φ (U+V) = φ U + φ V
  smul : ∀ (r : ℝ) (U : Op E), φ (r • U) = r * φ U
  one : φ 1 = 1
  pos : ∀ U : Op E, (∀ x : E, 0 ≤ (⟪x,U x⟫_ℂ).re) → 0 ≤ φ U

namespace State
variable {φ : Op E → ℝ} (h : State φ)
include h

def linear : Op E →ₗ[ℝ] ℝ where
  toFun := φ
  map_add' := h.add
  map_smul' := h.smul

theorem sub (U V : Op E) : φ (U-V) = φ U - φ V := map_sub h.linear _ _

theorem bound (V : Op E) : |φ V| ≤ ‖V‖ := by
  have hV (x : E) : |(⟪x,V x⟫_ℂ).re| ≤ (⟪x,(‖V‖ • (1 : Op E)) x⟫_ℂ).re := by
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,← Complex.coe_smul,
      inner_smul_right,Complex.re_ofReal_mul]
    have he : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [he]
    calc
      _ ≤ ‖⟪x,V x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖V‖ * ‖x‖) := mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have ha := h.pos (‖V‖ • (1 : Op E) + V) fun x => by
    rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    linarith only [(abs_le.mp (hV x)).1]
  have hb := h.pos (‖V‖ • (1 : Op E) - V) fun x => by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
    exact sub_nonneg.mpr (abs_le.mp (hV x)).2
  rw [h.add,h.smul,h.one,mul_one] at ha
  rw [h.sub,h.smul,h.one,mul_one] at hb
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

def continuousLinear : Op E →L[ℝ] ℝ :=
  h.linear.mkContinuous 1 fun V => by rw [Real.norm_eq_abs,one_mul]; exact h.bound V

omit h in
theorem vector {x : E} (hx : ‖x‖ = 1) : State (fun V : Op E => (⟪x,V x⟫_ℂ).re) where
  add U V := by rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  smul r U := by
    rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  one := by
    rw [ContinuousLinearMap.one_apply]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) x).trans (by rw [hx,one_pow])
  pos _ hV := hV x

omit h in
theorem closed : IsClosed {φ : Op E → ℝ | State φ} := by
  have hiff (ψ : Op E → ℝ) : State ψ ↔
      (∀ U V, ψ (U+V) = ψ U + ψ V) ∧
      (∀ (r : ℝ) U, ψ (r • U) = r * ψ U) ∧
      ψ 1 = 1 ∧ ∀ U : Op E, (∀ x : E, 0 ≤ (⟪x,U x⟫_ℂ).re) → 0 ≤ ψ U :=
    ⟨fun h => ⟨h.add,h.smul,h.one,h.pos⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [hiff,setOf_and,setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun U => isClosed_iInter fun V =>
      isClosed_eq (continuous_apply _) ((continuous_apply U).add (continuous_apply V))
  · exact isClosed_iInter fun r => isClosed_iInter fun U =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact isClosed_iInter fun U => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)

omit h in
theorem compact : IsCompact {φ : Op E → ℝ | State φ} := by
  have hc : IsCompact (Set.pi univ (fun V : Op E => Icc (-‖V‖) ‖V‖)) :=
    isCompact_univ_pi fun V => isCompact_Icc
  exact hc.of_isClosed_subset closed fun φ hφ V _ => abs_le.mp ((show State φ from hφ).bound V)

#print axioms bound
#print axioms compact
end State
end ADM.Slice.Endpoint
