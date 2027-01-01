import SliceLeak
import SliceEventsTransport

/-! # The minimum norm vector of a translated convex hull is invariant -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

/-- The physical states are exactly the vectors fixed by every shift.
The shifts need only be isometries on the Hilbert space in this argument. -/
structure Fixed (J : E →ₗᵢ[ℂ] F) (T : X → (F →ₗᵢ[ℂ] F)) : Prop where
  stable : ∀ d v, T d (J v) = J v
  full : ∀ v, (∀ d, T d v = v) → ∃ u, J u = v

/-- Covariance only on physical inputs. -/
def Moves (J : E →ₗᵢ[ℂ] F) (T : X → (F →ₗᵢ[ℂ] F)) (A : X → Op F) : Prop :=
  ∀ d x v, T d (A x (J v)) = A (d+x) (J v)

theorem fixed_point {w : X → F} (hw : ∀ d z, T d (w z) = w (d+z)) :
    ∃ v ∈ closure (convexHull ℝ (range w)), ∀ d, T d v = v := by
  letI := InnerProductSpace.rclikeToReal ℂ F
  let K := closure (convexHull ℝ (range w))
  have hc : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hn : K.Nonempty := ⟨w 0,subset_closure (subset_convexHull ℝ _ ⟨0,rfl⟩)⟩
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex hn isClosed_closure.isComplete hc 0
  refine ⟨v,hv,fun d => ?_⟩
  have hm : MapsTo (T d) (convexHull ℝ (range w)) (convexHull ℝ (range w)) := by
    apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (T d).toLinearMap)
    rintro _ ⟨z,rfl⟩
    exact subset_convexHull ℝ _ ⟨d+z,(hw d z).symm⟩
  have ht := hm.closure (T d).continuous hv
  have hu := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he _ ht
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc (u:=(0:F)) ht).mp (by simpa using he) _ hv
  rw [← sub_eq_zero,← norm_eq_zero]
  have hn' := real_inner_self_eq_norm_sq (T d v - v)
  simp only [zero_sub,inner_neg_left,inner_sub_left,inner_sub_right] at hn' hu hs
  nlinarith only [hn',hu,hs]
#print axioms fixed_point

end Reduction

end ADM.Slice
