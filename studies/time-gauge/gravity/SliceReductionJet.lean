import SliceReductionPersist
import SliceReductionDistance

/-! # Spatially separated form witnesses persist for differentiable readings -/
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

/-- A test using a single input and two fixed sites for the whole punctured neighborhood. -/
def Detected (J : E →ₗᵢ[ℂ] F) (A : X → Op F) (V : Op F) (P : ℝ → Op F)
    (y : X) (r h c K : ℝ) : Prop :=
    ∃ z : X, ∃ v : E, ‖v‖ = 1 ∧
      K * h^2 < (chord z y)^3 ∧
      c*h/2 < ‖⟪J v,(A z * V - V * A z) (J v)⟫_ℂ‖ ∧
      ∀ᶠ t : ℝ in 𝓝[≠] r, c*h/2 * |t-r| <
        ‖⟪J v,(A z * P t - P t * A z) (J v)⟫_ℂ‖

/-- A single input and fixed sites suffice for the entire punctured interval. -/
theorem Moves.jet
    {P : ℝ → Op F} {V : Op F} {h : ℝ}
    (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint V)
    (hA : ∀ z, ‖A z‖ ≤ M) (hB : ‖V‖ ≤ N/h)
    (hc : 0 < c) (hm : 0 ≤ M) (hn : 0 < N)
    (hh : 0 < h) (hu : h ≤ 1) (der : HasDerivAt P V r)
    (hS : c*h ≤ ‖compress J (A x) * compress J V - compress J V * compress J (A x)‖)
    (y : X) :
    Detected J A V P y r h c (c / (8*M*N+c) / (4*π)^3) := by
  unfold Detected
  obtain ⟨d,hd,hdu,he,hs⟩ := radius hc hm hn hh hu
  have hlt := lt_of_lt_of_le (show 3*(c*h)/4 < c*h by linarith [mul_pos hc hh]) hS
  obtain ⟨v,hv,hvz⟩ := m.scan q ha hb hA (ε:=c*h/2) (by positivity)
    (by positivity) hlt
  obtain ⟨z,hz,hw⟩ := hvz y d hd hdu (le_trans (by gcongr) hs)
  refine ⟨z,v,hv,?_,hw,test_persists (A z) der hw⟩
  rw [mul_pow] at he
  calc
    _ = (c / (8*M*N+c) * h^2) / (4*π)^3 := by ring
    _ = d^3 := by rw [← he]; field_simp
    _ < _ := pow_lt_pow_left₀ hz hd.le (by decide)
#print axioms Moves.jet

end Reduction

end ADM.Slice
