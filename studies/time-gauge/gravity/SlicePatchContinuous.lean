import SlicePatchLevel

/-! # Recovering every point of a weakly continuous field on the marked box -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

theorem slopeBox_supported : slopeBox ⊆ closure (interior slopeBox) := by
  rw [slopeBox,← Set.pi_univ_Icc,interior_pi_set finite_univ,closure_pi_set]
  intro x hx i hi
  change x i ∈ closure (interior (Icc ((0 : X) i) (2 * Real.pi)))
  rw [closure_interior_Icc (show ((0 : X) i) ≠ 2 * Real.pi from
    ne_of_lt (show 0 < 2 * Real.pi by positivity))]
  exact hx i hi

namespace PatchAt

/-- Each pair of vectors may have its own exceptional set in space.
Weak continuity removes those sets one scalar equation at a time. -/
theorem pointwise_of_test
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (he : ∀ (t : ℝ) (v : E), ∀ᵐ x ∂cell, F x (U t v) = U t (F x v)) :
    ∀ x ∈ slopeBox, ∀ t : ℝ, Commute (F x) (U t) := by
  intro x hx t
  change F x * U t = _
  ext v
  apply ext_inner_left ℂ
  intro u
  have h : (fun y => ⟪u,F y (U t v)⟫_ℂ) =ᵐ[cell]
      fun y => ⟪ContinuousLinearMap.adjoint (U t) u,F y v⟫_ℂ := by
    filter_upwards [he t v] with y hy
    rw [ContinuousLinearMap.adjoint_inner_left,hy]
  have hz := Measure.eqOn_of_ae_eq h (hc u (U t v))
    (hc (ContinuousLinearMap.adjoint (U t) u) v) slopeBox_supported hx
  simp only [ContinuousLinearMap.adjoint_inner_left] at hz
  exact hz

/-- No separability is needed when vectorwise integrability is supplied. -/
theorem pointwise_density (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (h : WeakDensity cell F a)
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t) :
    ∀ x ∈ slopeBox, ∀ t : ℝ, Commute (F x) (U t) :=
  pointwise_of_test hc (stationary_test hu hm h hs hA hp)

#print axioms slopeBox_supported
#print axioms pointwise_of_test
#print axioms pointwise_density
end PatchAt
end ADM.Slice
