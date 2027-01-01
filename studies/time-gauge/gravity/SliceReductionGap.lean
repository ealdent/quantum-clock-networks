import SliceReductionLocal

/-! # Minimum spacing between exact calibration times -/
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
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}
variable {P : ℝ → X → Op F} {b : ℝ}

/-- The maximal test separation from the size and reach of the local observable. -/
def gap (c k M : ℝ) :=
  min (k/(4*π)) (Real.sqrt (c/(2*M*M*(4*π/k)^3)))

theorem gap_pos (hc : 0 < c) (hk : 0 < k) (hm : 0 < M) :
    0 < gap c k M := by
  unfold gap
  positivity

theorem Response.gap_le (g : Response G c D)
    (hr : |r| ≤ D) (ht : |t| ≤ D) (q : Fixed J T) (m : Moves J T (P r))
    (hp : Events.Local P b k M) (hr' : |r-b| < k) (ht' : |t-b| < k)
    (h₁ : compress J (P r x) = G r x) (h₂ : compress J (P t y) = G t y)
    (hne : r ≠ t) : gap c k M ≤ |t-r| := by
  have hk := hp.speed
  have hm := hp.size
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [gap]
  rcases le_total (k/(4*π)) |t-r| with hs|hs
  · exact (min_le_left _ _).trans hs
  apply (min_le_right _ _).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨hd.le,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have ham (z : X) (hz : |t-r| < k * chord z y) :
      ‖P r z * P t y - P t y * P r z‖ ≤ 0 := by
    rw [(hp.commute z y r t hr' hz).eq,sub_self,norm_zero]
  have hub := m.cubic q (hp.self r) (hp.self t y) (hp.bound r hr') hk hd hs le_rfl ham x
  rw [h₁,h₂,zero_add] at hub
  apply le_of_mul_le_mul_right _ hd
  refine (g.lower _ _ hr ht x y).trans (hub.trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp.bound t ht' y)
    (show 0 ≤ 2*M by positivity)) (by positivity : 0 ≤ (4*π*|t-r|/k)^3)).trans_eq ?_
  ring
#print axioms gap_pos
#print axioms Response.gap_le

end Reduction

end ADM.Slice
