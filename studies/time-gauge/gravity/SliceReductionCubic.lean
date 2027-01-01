import SliceReductionMean

/-! # A cubic upper bound and a witness outside the cone on the unreduced space -/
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

variable {A : X → Op F} {B : Op F} {M ε k d : ℝ}

/-- The translated-grid bound survives reduction. No measurability of A
and no covariance law for B are needed. -/
theorem Moves.cubic (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (hA : ∀ z, ‖A z‖ ≤ M) (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π))
    (hε : 0 ≤ ε) {y : X} (hout : ∀ z, d < k * chord z y → ‖A z*B-B*A z‖ ≤ ε)
    (x : X) :
    ‖compress J (A x) * compress J B - compress J B * compress J (A x)‖ ≤
      ε + 2*M*‖B‖*(4*π*d/k)^3 := by
  obtain ⟨n,hn,ht⟩ := SiteGrid.cubic (F:=F) hk hd hs
  have hu := (m.average n).norm q (SiteGrid.average_self A ha n) hb
    (ht A B y hA hε hout) 0
  rwa [m.mean q hn x] at hu

theorem Moves.outside (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (hA : ∀ z, ‖A z‖ ≤ M) (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π))
    (hε : 0 ≤ ε) (x y : X)
    (h : ε + 2*M*‖B‖*(4*π*d/k)^3 <
      ‖compress J (A x) * compress J B - compress J B * compress J (A x)‖) :
    ∃ z, d < k * chord z y ∧ ε < ‖A z*B-B*A z‖ := by
  by_contra! hn
  exact h.not_ge (m.cubic q ha hb hA hk hd hs hε (y:=y) hn x)
#print axioms Moves.cubic
#print axioms Moves.outside

end Reduction

end ADM.Slice
