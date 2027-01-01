import SliceImpulse

/-! # A nonzero commuting velocity allows arbitrary energy shifts -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

/-- Strongly continuous orbits, with an instantaneous differentiable
domain dense in the original Hilbert space. No bounded generator. -/
structure EvolvesAt (U : ℝ → Op E) (t : ℝ) : Prop where
  joint : Continuous (fun p : ℝ × E => U p.1 p.2)
  inner : ∀ x y, ⟪U t x,U t y⟫_ℂ = ⟪x,y⟫_ℂ
  dense : Dense {x | ∃ w, HasDerivAt (fun s => U s x) w t}

/-- The energy expectation in frequency units for a differentiable
normalized vector. This definition does not require a spectral resolution. -/
def Attains (U : ℝ → Op E) (t e : ℝ) : Prop :=
  ∃ x w : E, ‖x‖ = 1 ∧ HasDerivAt (fun s => U s x) w t ∧ -(⟪U t x,w⟫_ℂ).im = e

/-- The derivative of the Heisenberg measurement controls the exact
energy change, with the sign fixed by U' = -i H U. -/
theorem kick_energy (hu : EvolvesAt U t) (hy : IsSelfAdjoint Y)
    (hi : ∀ s, U s * Z s = Y * U s) (x w : E) (V : Op E) (a : ℝ) :
    -(⟪U t (kick a (Z t) x),kick a Y (w - (Complex.I * (a:ℂ)) • U t (V x))⟫_ℂ).im =
      -(⟪U t x,w⟫_ℂ).im + a * (⟪x,V x⟫_ℂ).re := by
  rw [← ContinuousLinearMap.mul_apply,kick_intertwine a (hi t),ContinuousLinearMap.mul_apply,
    kick_inner a hy,inner_sub_right,inner_smul_right,hu.inner]
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

/-- Polarization and continuity suffice. The dense set need not be a
linear subspace or a common invariant core. -/
theorem detect_dense {D : Set E} (hu : Dense D) (hv : IsSelfAdjoint V) (hne : V ≠ 0) :
    ∃ x ∈ D, (⟪x,V x⟫_ℂ).re ≠ 0 := by
  by_contra! h
  have he : (fun x : E => ⟪V x,x⟫_ℂ) = fun _ => 0 := by
    refine funext fun z => closure_minimal (s:=D)
      (t:={x | ⟪V x,x⟫_ℂ = 0}) ?_ (isClosed_eq (V.continuous.inner continuous_id)
        continuous_const) (hu z)
    intro x hw
    have hs : ⟪V x,x⟫_ℂ = ⟪x,V x⟫_ℂ := hv.isSymmetric x x
    have ht : conj ⟪x,V x⟫_ℂ = ⟪x,V x⟫_ℂ := (inner_conj_symm _ _).trans hs
    change ⟪V x,x⟫_ℂ = 0
    rw [hs]
    apply Complex.ext (h x hw)
    have him := congrArg Complex.im ht
    simp only [Complex.conj_im] at him
    rw [Complex.zero_im]
    linarith
  have hz := (inner_map_self_eq_zero V.toLinearMap).mp (fun x => congrFun he x)
  exact hne (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hz x)

theorem EvolvesAt.detect (hu : EvolvesAt U t) (hv : IsSelfAdjoint V) (hne : V ≠ 0) :
    ∃ x w : E, HasDerivAt (fun s => U s x) w t ∧ (⟪x,V x⟫_ℂ).re ≠ 0 := by
  obtain ⟨x,⟨w,hw⟩,h⟩ := detect_dense hu.dense hv hne
  exact ⟨x,w,hw,h⟩
#print axioms detect_dense
#print axioms kick_energy
#print axioms EvolvesAt.detect

end ADM.Slice
