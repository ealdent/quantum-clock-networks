import SliceReductionPersist
import SliceSiteScan

/-! # A single neutral witness for a commutator before projection -/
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

/-- A unit vector can be chosen first. Every sufficiently small exclusion
radius then leaves a witness on that vector at some more distant site. -/
theorem Moves.scan (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (hA : ∀ z, ‖A z‖ ≤ M) {ε R : ℝ} (hε : 0 ≤ ε)
    (hR : 0 ≤ R) (h : R < ‖compress J (A x) * compress J B - compress J B * compress J (A x)‖) :
    ∃ v : E, ‖v‖ = 1 ∧
      ∀ (y : X) (d : ℝ), 0 < d → d ≤ 1/(4*π) →
      ε + 2*M*‖B‖*(4*π*d)^3 ≤ R →
      ∃ z : X, d < chord z y ∧ ε < ‖⟪J v,(A z*B-B*A z) (J v)⟫_ℂ‖ := by
  obtain ⟨v,hv,h₁⟩ := unit_test (compress_selfAdjoint J (ha x)) (compress_selfAdjoint J hb) hR h
  refine ⟨v,hv,?_⟩
  intro y d hd hd' he
  by_contra! hf
  obtain ⟨n,hn,hs⟩ := SiteGrid.scan_cubic (F:=F) (G:=ℂ) zero_lt_one hd hd'
  have hu := (m.average n).form_test q (SiteGrid.average_self A ha n) hb v
    (R:=R) (x:=(0:X))
  rw [m.mean q hn x] at hu
  refine h₁.not_ge (hu ?_)
  intro z
  have ht := hs (test (J v)) A B y (test_norm ((J.norm_map _).trans hv))
    hA hε (fun u h' => hf u (by simpa using h')) z
  rw [div_one,test_apply] at ht
  exact ht.trans he
#print axioms Moves.scan

end Reduction

end ADM.Slice
