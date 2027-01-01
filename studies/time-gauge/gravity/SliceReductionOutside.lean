import SliceReductionResponse

/-! # A lower bound outside a proposed cone for every sufficiently close pair -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}

/-- A comparison of the linear response with the volume of a cone of
half-chord radius d/k. All constants are explicit. -/
theorem Response.outside (g : Response G c D) (hr : |r| ≤ D) (ht : |t| ≤ D)
    (hd : 0 < |t-r|) (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (hA : ∀ z, ‖A z‖ ≤ M) (hB : ‖B‖ ≤ N)
    (h₁ : compress J (A x) = G r x) (h₂ : compress J B = G t y)
    (hk : 0 < k) (hs : |t-r| ≤ k/(4*π))
    (hc : 2*M*N*(4*π/k)^3*|t-r|^2 < c/2) :
    ∃ z, |t-r| < k * chord z y ∧ (c/2)*|t-r| < ‖A z*B-B*A z‖ := by
  have hm := (norm_nonneg _).trans (hA x)
  have hc' : 0 < c := g.pos
  apply m.outside q ha hb hA hk hd hs (by positivity) x y
  rw [h₁,h₂]
  refine lt_of_lt_of_le ?_ (g.lower r t hr ht x y)
  have hx : 2*M*‖B‖*(4*π*|t-r|/k)^3 ≤ 2*M*N*(4*π/k)^3*|t-r|^2*|t-r| := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
      (show 0 ≤ 2*M by positivity)) (by positivity : 0 ≤ (4*π*|t-r|/k)^3)).trans_eq ?_
    ring
  linarith only [hx,mul_lt_mul_of_pos_right hc hd]

theorem short_interval (hc : 0 < c) (hk : 0 < k) (r M N : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 r, |t-r| ≤ k/(4*π) ∧ 2*M*N*(4*π/k)^3*|t-r|^2 < c/2 := by
  have f : Continuous (fun t : ℝ => |t-r|) := by fun_prop
  have g : Continuous (fun t : ℝ => 2*M*N*(4*π/k)^3*|t-r|^2) := by fun_prop
  exact ((f.continuousAt.eventually (gt_mem_nhds (show |r-r| < k/(4*π) by
    rw [sub_self,abs_zero]; positivity))).mono fun _ h => h.le).and
    (g.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hc)))
#print axioms Response.outside
#print axioms short_interval

end Reduction

end ADM.Slice
