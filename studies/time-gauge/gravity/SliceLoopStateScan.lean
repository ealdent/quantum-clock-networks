import SliceLoopStateForm

/-! # Cubic averaging on one covariant input -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

/-- Covariance only at the reference time, only on one input. -/
def Orbit (τ : X → (E →ₗᵢ[ℂ] E)) (P : X → Op E) (u : E) : Prop :=
  ∀ a x, τ a (P x u) = P (a+x) u

/-- Just two reduced vector outputs are involved. No intermediate
projection is made in the large-space skew expectation. -/
theorem scan {P : X → Op E} {Y : Op E} {d ε : ℝ} (q : Fixed J τ)
    (m : Orbit τ P (J ξ))
    (hX : ‖P 0‖ ≤ R) (hY : ‖Y‖ ≤ R) (hd : 0 < d) (hs : d ≤ 1/(4*π))
    (he : 0 ≤ ε) (hbudget : ε + 2*R*R*(4*π*d)^3 ≤ c*|t-r|)
    (hsk : c*‖ξ‖^2 * |t-r| < skew (compress J (P x) ξ) (compress J Y ξ)) (y : X) :
    ∃ z : X, d < chord z y ∧ ε*‖ξ‖^2 < skew (P z (J ξ)) (Y (J ξ)) := by
  by_contra! hout
  have h := LocalForm.cubic (w:=fun x => P x (J ξ)) (b:=Y (J ξ)) q m hd hs
    (mul_nonneg he (sq_nonneg _)) hout
  have h₁ := q.adjoint_shift x (P 0 (J ξ))
  rw [m,add_zero] at h₁
  rw [← h₁] at h
  change skew (compress J (P x) ξ) (compress J Y ξ) ≤ _ at h
  have hR := (norm_nonneg _).trans hX
  have hf : ‖P 0 (J ξ)‖ ≤ R * ‖ξ‖ := by
    refine ((P 0).le_opNorm _).trans ?_
    rw [J.norm_map]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  have hg : ‖Y (J ξ)‖ ≤ R * ‖ξ‖ := by
    refine (Y.le_opNorm _).trans ?_
    rw [J.norm_map]
    exact mul_le_mul_of_nonneg_right hY (norm_nonneg _)
  apply hsk.not_ge
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)) hg
      (norm_nonneg _) (by positivity)) (by positivity))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖ξ‖)]

/-- A fixed scalar response forces discrepancies on every route through
the selected events, on one of two explicitly named vectors. -/
theorem outside (p : Patch F T M v w b k R)
    (hr : |r-b| < k) (ht : |t-b| < k)
    (q : Fixed J τ) (m : Orbit τ (observed F T M v w r r) (J ξ))
    {d : ℝ} (hd : 0 < d) (hs : d ≤ 1/(4*π)) (hδ : |t-r| ≤ k*d)
    (hσ : 0 ≤ σ)
    (hbudget : 2*R*(1+R)*σ*|t-r| + 2*R*R*(4*π*d)^3 ≤ c*|t-r|)
    (hsk : c*‖ξ‖^2 * |t-r| < skew (compress J (observed F T M v w r r x) ξ)
      (compress J (observed F T M v w r t y) ξ)) :
    ∃ z : X, d < chord z y ∧ ∀ B ∈ EU F spatial, ∀ i j, B i = (r,z) → B j = (t,y) →
       σ*‖ξ‖*|t-r| < error T r B t (J ξ) ∨
       σ*‖ξ‖*|t-r| < error T r B t (observed F T M v w r r z (J ξ)) := by
  have hR := p.size
  obtain ⟨z,hz,h⟩ := scan (x:=x) (Y:=observed F T M v w r t y) q m (p.norm _ hr 0) (p.norm _ ht y) hd hs
    (by positivity) hbudget hsk y
  refine ⟨z,hz,?_⟩
  intro B hb i j h₁ h₂
  apply detects p hr ht (hδ.trans_lt (mul_lt_mul_of_pos_left hz p.speed)) hb h₁ h₂
  refine lt_of_eq_of_lt ?_ h
  rw [J.norm_map]
  ring

#print axioms scan
#print axioms outside
end ADM.Slice.Holonomy.State
