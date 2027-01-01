import SliceHolonomyCostSpacing

/-! # Scalar phases cannot supply the response, even to second order -/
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

namespace Patch
variable (p : Patch F T M v w b k R)
include p

/-- The full first jet converges, but no quadratic estimate holds for
the operator-norm distance from the scalar operators. The scalar can be
chosen afresh for each individual loop. -/
theorem phase_obstruction (H : SmoothFamily F) (hp : Periodic F spatial)
    (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (meter F T M O v w t y) = G t y →
      ∃ z B d, 0 < d ∧ d < δ ∧ |t-r| ≤ d ∧ Joint F r t z y B d ∧
        ∀ phase : ℂ, C*d^2 < ‖T.around O (horizontal r) B (horizontal t) - phase • (1 : Op E)‖ := by
  have hR := p.size
  obtain ⟨σ,hσ,hs⟩ := exists_between (div_pos g.pos (show 0 < 2*R by positivity))
  obtain ⟨α,L,_,hL,hnear⟩ := p.shrinking H hp g hr hr' q m hx hσ.le hs
  have hsize : ∀ᶠ t in 𝓝 r, L*scale r t^2 < δ :=
    (((scale_limit r).pow 2).const_mul L).eventually (gt_mem_nhds (by simpa using hδ))
  have hsmall : ∀ᶠ t in 𝓝 r, 2*R*C*L^2*scale r t < σ :=
    ((scale_limit r).const_mul (2*R*C*L^2)).eventually (gt_mem_nhds (by simpa using hσ))
  have hK : ∀ᶠ t in 𝓝 r, |t-b| < k :=
    (show Continuous (fun t : ℝ => |t-b|) by fun_prop).continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin,hnear,
    (hsize.and (hsmall.and hK)).filter_mono nhdsWithin_le_nhds] with t hne h ht y hy
  have hu := scale_pos (show t ≠ r from hne)
  obtain ⟨z,B,_,hd,hB,hc⟩ := h y hy
  refine ⟨z,B,L*scale r t^2,by positivity,ht.1,hd,hB,?_⟩
  intro phase
  have he := (hc.at_joint hB).1.trans (p.price_phase ht.2.2 phase)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*R by positivity)
  refine lt_of_lt_of_le ?_ he
  rw [← scale_pow r t]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right ht.2.1 (pow_pos hu 3))

/-- A quadratic response modulo arbitrary phase already isolates the
physical calibration, without assuming differentiability of transport. -/
theorem isolated_of_quadratic (H : SmoothFamily F) (hp : Periodic F spatial)
    (g : Response G c D) (hr : |r-b| < k) (hr' : |r| < D)
    (q : Fixed J τ) (m : Moves J τ (meter F T M O v w r))
    (hx : compress J (meter F T M O v w r x) = G r x)
    {δ C : ℝ} (hδ : 0 < δ)
    (hO : ∀ t z y B d, 0 < d → d < δ → |t-r| ≤ d → Joint F r t z y B d →
      ∃ phase : ℂ, ‖T.around O (horizontal r) B (horizontal t) - phase • (1 : Op E)‖ ≤ C*d^2) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (meter F T M O v w t y) ≠ G t y := by
  filter_upwards [p.phase_obstruction H hp g hr hr' q m hx hδ C] with t h y hy
  obtain ⟨z,B,d,hd,hsmall,htr,hB,hphase⟩ := h y hy
  obtain ⟨phase,hp⟩ := hO t z y B d hd hsmall htr hB
  exact (hphase phase).not_ge hp

#print axioms phase_obstruction
#print axioms isolated_of_quadratic
end Patch
end ADM.Slice.Holonomy
