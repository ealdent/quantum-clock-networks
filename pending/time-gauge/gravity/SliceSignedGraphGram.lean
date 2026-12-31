import SliceSignedGraphBase

/-! # Mixed inverse metric entries at a tilted spatial plane -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

open Cone ContinuousMeter

variable {z : Jet} {e : V} {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
  {f : Frame} {l : Cov} {t : ℝ}

private theorem inverse_form (hz : z ∈ f.dom) (a b : V →L[ℝ] ℝ) :
    (a.comp z.2) (f.up z (b.comp z.2)) - a (f.n z) * b (f.n z) =
      a ((f.g z.1).inverse b) := by
  have he := congrArg a (f.split_formula hz ((f.g z.1).inverse b))
  rw [Dual.lower_raise (Dual.covered_of_jet hz), map_add, map_smul, smul_eq_mul] at he
  rw [he, ContinuousLinearMap.comp_apply]
  ring

private theorem compare_form (hz : z ∈ f.dom) (ht : slant z e l t ∈ f.dom)
    (a b : V →L[ℝ] ℝ) :
    (a.comp (slant z e l t).2) (f.up (slant z e l t) (b.comp (slant z e l t).2)) -
        a (f.n (slant z e l t)) * b (f.n (slant z e l t)) =
      (a.comp z.2) (f.up z (b.comp z.2)) - a (f.n z) * b (f.n z) :=
  (inverse_form ht a b).trans (inverse_form hz a b).symm

private theorem pullback (ha : Adapted z e π α) (l a : Cov) (t : ℝ) :
    (a.comp π).comp (slant z e l t).2 = a ∧ (a.comp π).comp z.2 = a := by
  constructor
  · exact ContinuousLinearMap.ext fun x => congrArg a (ha.proj_slant l t x)
  · exact ContinuousLinearMap.ext fun x => congrArg a (ha.proj x)

/-- The input covector may be independent of the tilt. -/
theorem mixed_speed (ha : Adapted z e π α) (hz : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) (a : Cov) :
    speedAt f z e π α l t * a (π (f.n (slant z e l t))) =
      (α (f.n z) - t * l (π (f.n z))) * a (π (f.n z)) + t * l (f.up z a) := by
  have h₁ : (α - t • l.comp π).comp (slant z e l t).2 = 0 :=
    ContinuousLinearMap.ext (ha.conormal l t)
  have h₂ : (α - t • l.comp π).comp z.2 = (-t) • l :=
    ContinuousLinearMap.ext fun x => by simp [ha.ann,ha.proj]
  obtain ⟨h₃,h₄⟩ := pullback ha l a t
  have he := compare_form hz ht (α - t • l.comp π) (a.comp π)
  rw [h₁,h₂,h₃,h₄] at he
  simp only [speedAt, ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at he ⊢
  linear_combination -he

/-- Both tangential covectors may be independent of the tilt. -/
theorem mixed_pair (ha : Adapted z e π α) (hz : z ∈ f.dom)
    (ht : slant z e l t ∈ f.dom) (a b : Cov) :
    a (f.up (slant z e l t) b) - a (π (f.n (slant z e l t))) * b (π (f.n (slant z e l t))) =
      a (f.up z b) - a (π (f.n z)) * b (π (f.n z)) := by
  obtain ⟨h₁,h₂⟩ := pullback ha l a t
  obtain ⟨h₃,h₄⟩ := pullback ha l b t
  have he := compare_form hz ht (a.comp π) (b.comp π)
  rw [h₁,h₂,h₃,h₄] at he
  exact he

#print axioms mixed_speed
#print axioms mixed_pair
end ADM.Slice.Signed
