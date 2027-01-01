import SliceHolonomyCostNear

/-! # Reduction to the horizontal triangle when one endpoint varies smoothly -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open scoped Topology ContDiff InnerProductSpace Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {G : ℝ → X → Op W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

namespace Transport
variable (T : Transport E)

/-- Only the last comparison depends on physical time. All derivatives of
this map are operator-norm derivatives. -/
def leg (r : ℝ) (B : Surface) (s : ℝ) : Op E :=
  ((T.move B (horizontal s)).trans (T.move (horizontal r) B)).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] in
theorem leg_apply (r : ℝ) (B : Surface) (s : ℝ) (v : E) :
    T.leg r B s v = T.move (horizontal r) B (T.move B (horizontal s) v) := rfl

omit [CompleteSpace E] in
theorem leg_self (r : ℝ) (B : Surface) : T.leg r B r = 1 := by
  ext v
  exact T.undo _ _ v

omit [CompleteSpace E] in
/-- Comparing two loops cancels the long leg from the anchor exactly. -/
theorem norm_around_sub_loop (O B : Surface) (r t : ℝ) :
    ‖T.around O (horizontal r) B (horizontal t) - T.loop O (horizontal t) (horizontal r)‖ =
      ‖T.leg r B t - T.leg r (horizontal r) t‖ := by
  have hx (v : E) :
      ‖(T.around O (horizontal r) B (horizontal t) - T.loop O (horizontal t) (horizontal r)) v‖ =
      ‖(T.leg r B t - T.leg r (horizontal r) t) v‖ := by
    simp only [ContinuousLinearMap.sub_apply,around_apply,loop_apply,leg_apply,T.refl,
      ← map_sub,LinearIsometryEquiv.norm_map]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [hx]
    exact ContinuousLinearMap.le_opNorm _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [← hx]
    exact ContinuousLinearMap.le_opNorm _ _

/-- Joint continuity at the collapsed leg of just the time derivative,
where surfaces approach in the uniform first jet. There is no derivative
in the surface variable. -/
def TimeRegular (F : Ω → Frame) (r : ℝ) : Prop :=
  ∃ D : Op E, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ B ∈ EU F spatial,
    (∀ u, ‖jet B u - jet (horizontal r) u‖ < δ) →
    ∀ s, |s-r| < δ → DifferentiableAt ℝ (T.leg r B) s ∧ ‖deriv (T.leg r B) s - D‖ ≤ ε

variable {T}
omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
theorem TimeRegular.small (hT : T.TimeRegular F r)
    (ha : horizontal r ∈ EU F spatial) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ B ∈ EU F spatial,
      (∀ u, ‖jet B u - jet (horizontal r) u‖ < δ) →
      ∀ t, |t-r| < δ → ‖T.leg r B t - T.leg r (horizontal r) t‖ ≤ ε * |t-r| := by
  obtain ⟨D,hD⟩ := hT
  obtain ⟨δ,hδ,hc⟩ := hD _ (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro B hB hnear t ht
  have h₁ := hc B hB hnear
  have h₂ := hc _ ha (fun _ => by simpa using hδ)
  have hi (s : ℝ) (hs : s ∈ Metric.ball r δ) : |s-r| < δ := by
    rwa [Metric.mem_ball,Real.dist_eq] at hs
  have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := T.leg r B - T.leg r (horizontal r))
    (f' := fun s => deriv (T.leg r B) s - deriv (T.leg r (horizontal r)) s) (C := ε)
    (fun s hs => ((h₁ s (hi s hs)).1.hasDerivAt.sub
      (h₂ s (hi s hs)).1.hasDerivAt).hasDerivWithinAt)
    (fun s hs => (norm_sub_le_norm_sub_add_norm_sub _ D _).trans (by
      rw [norm_sub_rev D]
      linarith only [(h₁ s (hi s hs)).2,(h₂ s (hi s hs)).2]))
    (Metric.mem_ball_self hδ) (show t ∈ Metric.ball r δ by rwa [Metric.mem_ball,Real.dist_eq])
  simpa only [Pi.sub_apply,leg_self,sub_self,sub_zero,Real.norm_eq_abs] using h

#print axioms norm_around_sub_loop
#print axioms TimeRegular.small
end Transport
end ADM.Slice.Holonomy
