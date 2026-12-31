import SliceConeObliqueBase
import SliceDualBase

/-! # Two inverse-metric pairings along an oblique tilt -/
noncomputable section
namespace ADM.Slice.Cone
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {z : Jet} {e : V} {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
  {f g : Frame} {l : Cov} {t : ℝ}

/-- The inverse spacetime pairing is computed by contraction of a pair
of pullbacks minus the two signed normal coefficients. -/
private theorem inverse_pair (hz : z ∈ f.dom) (a b : V →L[ℝ] ℝ) :
    (a.comp z.2) (f.up z (b.comp z.2)) - a (f.n z) * b (f.n z) =
      a ((f.g z.1).inverse b) := by
  have h := congrArg a (f.split_formula hz ((f.g z.1).inverse b))
  rw [Dual.lower_raise (Dual.covered_of_jet hz), map_add, map_smul, smul_eq_mul] at h
  rw [h, ContinuousLinearMap.comp_apply]
  ring

/-- The event and its metric stay fixed while its tangent plane changes. -/
private theorem compare_pair (hz : z ∈ f.dom) (ht : slant z e l t ∈ f.dom)
    (a b : V →L[ℝ] ℝ) :
    (a.comp (slant z e l t).2) (f.up (slant z e l t) (b.comp (slant z e l t).2)) -
        a (f.n (slant z e l t)) * b (f.n (slant z e l t)) =
      (a.comp z.2) (f.up z (b.comp z.2)) - a (f.n z) * b (f.n z) :=
  (inverse_pair ht a b).trans (inverse_pair hz a b).symm

private theorem Adapted.forms (ha : Adapted z e π α) (l : Cov) (t : ℝ) :
    (α - t • l.comp π).comp (slant z e l t).2 = 0 ∧
    (α - t • l.comp π).comp z.2 = (-t) • l ∧
    (l.comp π).comp (slant z e l t).2 = l ∧
    (l.comp π).comp z.2 = l := by
  refine ⟨ContinuousLinearMap.ext (ha.conormal l t), ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    simp [ha.ann, ha.proj]
  · apply ContinuousLinearMap.ext
    intro x
    simp [ha.proj_slant]
  · apply ContinuousLinearMap.ext
    intro x
    simp [ha.proj]

/-- The signed conormal value has a quadratic square. This formula
includes the spatial drift of the initial normal. -/
theorem slant_square (ha : Adapted z e π α) (hz : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) :
    (speedAt f z e π α l t)^2 =
      (α (f.n z) - t * l (π (f.n z)))^2 - t^2 * l (f.up z l) := by
  obtain ⟨h₁,h₂,-,-⟩ := ha.forms l t
  have he := compare_pair hz ht (α - t • l.comp π) (α - t • l.comp π)
  rw [h₁,h₂] at he
  simp only [speedAt, ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
    map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at he ⊢
  linear_combination -he

/-- Mixed and tangential entries of the same inverse Gram matrix. -/
theorem slant_mixed (ha : Adapted z e π α) (hz : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) :
    speedAt f z e π α l t * l (π (f.n (slant z e l t))) =
        (α (f.n z) - t * l (π (f.n z))) * l (π (f.n z)) + t * l (f.up z l) ∧
    l (f.up (slant z e l t) l) - (l (π (f.n (slant z e l t))))^2 =
        l (f.up z l) - (l (π (f.n z)))^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.forms l t
  constructor
  · have he := compare_pair hz ht (α - t • l.comp π) (l.comp π)
    rw [h₁,h₂,h₃,h₄] at he
    simp only [speedAt, ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at he ⊢
    linear_combination -he
  · have he := compare_pair hz ht (l.comp π) (l.comp π)
    rw [h₃,h₄] at he
    simpa only [ContinuousLinearMap.comp_apply, sq] using he

/-- The determinant of the two-covector Gram matrix does not change.
No sign assumption, division, or nonvanishing test is needed. -/
theorem slant_raise (ha : Adapted z e π α) (hz : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) :
    (speedAt f z e π α l t)^2 * l (f.up (slant z e l t) l) =
      l (f.up z l) * (α (f.n z))^2 := by
  obtain ⟨hm,hd⟩ := slant_mixed ha hz ht
  calc
    _ = (speedAt f z e π α l t)^2 *
          (l (f.up (slant z e l t) l) - (l (π (f.n (slant z e l t))))^2) +
          (speedAt f z e π α l t * l (π (f.n (slant z e l t))))^2 := by ring
    _ = _ := by rw [hd,hm,slant_square ha hz ht]; ring

#print axioms slant_square
#print axioms slant_mixed
#print axioms slant_raise
end ADM.Slice.Cone
