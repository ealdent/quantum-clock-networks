import SliceCyclicLimit
import SliceCyclicBand

/-! # Local vanishing on a semibounded unitary orbit determines global vanishing -/
noncomputable section
namespace ADM.Slice.Cyclic
open Filter Set Pair GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x y : E} {c σ τ m d r : ℝ} {z : ℂ}

/-- No unit norm, finite generator norm or finite mean energy is required. -/
theorem rigid (hu : GroupLaw U) (hl : Lower U c) (x y : E) {m d : ℝ}
    (hd : 0 < d) (hz : ∀ t : ℝ, |t-m| < d → ⟪y,U t x⟫_ℂ = 0) : ⟪y,x⟫_ℂ = 0 := by
  apply rigid_of_interior hu hl
  intro r hr
  exact band hd hr (probe_diff hu c x y) (probe_bound hu hl x y) (probe_boundary hu c hz)

theorem rigid_all (hu : GroupLaw U) (hl : Lower U c) (x y : E) {m d : ℝ}
    (hd : 0 < d) (hz : ∀ t : ℝ, |t-m| < d → ⟪y,U t x⟫_ℂ = 0)
    (t : ℝ) : ⟪y,U t x⟫_ℂ = 0 := by
  apply rigid hu hl (U t x) y (m := m-t) hd
  intro s hs
  rw [← ContinuousLinearMap.mul_apply,← hu.add]
  exact hz _ (by rwa [show s+t-m = s-(m-t) by ring])

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A bounded linear operator killing an open orbit segment kills the entire orbit. -/
theorem vanish (hu : GroupLaw U) (hl : Lower U c) (x : E) (A : E →L[ℂ] F)
    {m d : ℝ} (hd : 0 < d) (hz : ∀ t : ℝ, |t-m| < d → A (U t x) = 0)
    (t : ℝ) : A (U t x) = 0 := by
  have hv : ∀ s : ℝ, |s-m| < d →
      ⟪ContinuousLinearMap.adjoint A (A (U t x)), U s x⟫_ℂ = 0 := by
    intro s hs
    rw [ContinuousLinearMap.adjoint_inner_left,hz _ hs,inner_zero_right]
  have he := rigid_all hu hl _ _ hd hv t
  rw [ContinuousLinearMap.adjoint_inner_left] at he
  exact inner_self_eq_zero.mp he

#print axioms rigid
#print axioms rigid_all
#print axioms vanish
end ADM.Slice.Cyclic
