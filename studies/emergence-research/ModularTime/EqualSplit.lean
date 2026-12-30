import ModularTime.ComparisonPlane

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

/-- A passing ray with vacuum amplitude rescaled to one and
continuum part of norm one. Equivalently, the two Born weights
in the normalized ray are equal. -/
def balanced (f : ℝ → ℂ) :=
  Measurable f ∧ LocallyIntegrable f volume ∧ unit f ∧ square 1 f

variable {f g : ℝ → ℂ} {s t : ℝ}

theorem balance (s : ℝ) : balanced (wave (mark s)) := by
  have u := realized (mark s)
  exact ⟨u.1,u.2.1,u.2.2.1,passes _ 1⟩

theorem mark_eq {z : ℂ} (b : z.re = -(1:ℝ)/2) : pole (mark (-z.im)) = z := by
  apply Complex.ext
  · rw [damp,b];simp [mark]
  simp [pole,mark]

theorem finds (h : balanced f) : ∃ t, f =ᵐ[line] wave (mark t) := by
  obtain ⟨m,l,a,k⟩ := h
  obtain ⟨_,z,p⟩ := passing k m l (active a)
  have u := amplitude a p
  have v := congrArg (fun x : ℝ => x^2) u
  simp only [norm_one,one_pow,Real.sq_sqrt (show 0 ≤ -2*z.re by linarith [decays a p])] at v
  have e := mark_eq (show z.re = -1/2 by linarith)
  refine ⟨-z.im,?_⟩
  filter_upwards [p] with x q
  rw [wave,e,q]
  simp [mark]

def triangle (f g : ℝ → ℂ) : ℂ := (1 + dot f g) / 4

/-- The marked ground ray and the two accepted balanced rays give
a phase-independent three-ray product. Its value recovers time. -/
theorem recovers (u : f =ᵐ[line] wave (mark s)) (v : g =ᵐ[line] wave (mark t)) :
    (4*triangle f g - 1)⁻¹ = 1 + ((t-s:ℝ):ℂ) * Complex.I := by
  rw [triangle,show (4:ℂ)*((1+dot f g)/4)-1 = dot f g by ring]
  apply (timed (s := t-s) u v).mpr
  simp [mark]

theorem diameter (s t : ℝ) :
    dot (wave (mark s)) (wave (mark t)) = (1 + ((t-s:ℝ):ℂ)*Complex.I)⁻¹ := by
  have h : after (wave (mark s)) (wave (mark t)) (t-s) := by
    apply (timed (Filter.EventuallyEq.rfl (f := wave (mark s)))
      (Filter.EventuallyEq.rfl (f := wave (mark t)))).mpr
    simp [mark]
  rw [after] at h
  rw [← h,inv_inv]

end ModularTime.RayModel
end
