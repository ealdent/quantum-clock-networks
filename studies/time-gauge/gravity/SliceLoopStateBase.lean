import SliceHolonomyCost
import SliceLocalFormMetric

/-! # A state-dependent loop estimate at the reference anchor -/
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

/-- A skew expectation with no operator products in its statement. -/
def skew (v w : E) : ℝ := ‖⟪v,w⟫_ℂ - ⟪w,v⟫_ℂ‖

/-- Initial data go forward from the reference horizontal surface to B,
then forward from B to the second horizontal surface. -/
def forward (T : Transport E) (r : ℝ) (B : Surface) (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (T.move B (horizontal r)).trans (T.move (horizontal t) B)

/-- Forward discrepancy on a single vector. -/
def error (T : Transport E) (r : ℝ) (B : Surface) (t : ℝ) (u : E) : ℝ :=
  ‖T.move (horizontal t) (horizontal r) u - forward T r B t u‖

omit [CompleteSpace E] in
theorem forward_apply (T : Transport E) (r : ℝ) (B : Surface) (t : ℝ) (u : E) :
    forward T r B t u = T.move (horizontal t) B (T.move B (horizontal r) u) := rfl

omit [CompleteSpace E] in
theorem forward_zero (T : Transport E) (r : ℝ) (B : Surface) (u : E) :
    forward T r B r u = u := T.undo _ _ _

omit [CompleteSpace E] in
theorem forward_direct (T : Transport E) (r t : ℝ) (u : E) :
    forward T r (horizontal r) t u = T.move (horizontal t) (horizontal r) u := by
  rw [forward_apply,T.refl]

omit [CompleteSpace E] in
theorem error_loop (T : Transport E) (r t : ℝ) (B : Surface) (u : E) :
    error T r B t u = ‖u - T.loop B (horizontal r) (horizontal t) u‖ := by
  rw [error,← (T.move B (horizontal t)).norm_map (T.move (horizontal t) (horizontal r) u - _),
    map_sub,forward_apply,T.undo,← (T.move (horizontal r) B).norm_map (_ - T.move B (horizontal r) u),
    map_sub,T.undo,Transport.loop_apply,norm_sub_rev]

theorem skew_forward {X Y Z W : Op E} {U V : E ≃ₗᵢ[ℂ] E}
    (hZ : ∀ u, U (Z u) = Y (U u)) (hW : ∀ u, V (W u) = Y (V u))
    (hx : IsSelfAdjoint X) (hw : IsSelfAdjoint W) (hc : Commute X W)
    (hR : 0 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (u : E) :
    skew (X u) (Z u) ≤ 2*R*‖u‖*(‖U (X u) - V (X u)‖ + R*‖U u - V u‖) := by
  have he : ⟪V (X u),Y (V u)⟫_ℂ - ⟪Y (V u),V (X u)⟫_ℂ = 0 := by
    rw [← hW,V.inner_map_map,V.inner_map_map,← Reduction.comm_form hx hw,hc.eq,sub_self]
    simp
  have hv := LocalForm.calibration (U (X u)) (U (Z u)) (V (X u)) (Y (V u))
  rw [U.inner_map_map,U.inner_map_map,he,norm_zero,zero_add,hZ,V.norm_map,← map_sub] at hv
  have h₁ := (Y.le_opNorm (U u)).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  rw [U.norm_map] at h₁
  have h₂ := (X.le_opNorm u).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have h₃ := (Y.le_opNorm (U u - V u)).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  refine hv.trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

#print axioms error_loop
#print axioms skew_forward
end ADM.Slice.Holonomy.State
