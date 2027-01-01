import SliceNormalBase

/-! # First variation of the timelike normal with the event held fixed -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 960000

namespace Frame
variable (f : Frame) {z : Jet}


private theorem dn_identities (hz : z ∈ f.dom) (D : J) :
    f.g z.1 (fderiv ℝ f.n z (0,D)) (f.n z) = 0 ∧
    ∀ x : X, f.g z.1 (fderiv ℝ f.n z (0,D)) (z.2 x) = -f.g z.1 (f.n z) (D x) := by
  let γ : ℝ → Jet := fun t => (z.1, z.2 + t • D)
  have h₀ : γ 0 = z := by simp [γ]
  have hJ : HasDerivAt (fun t : ℝ => z.2 + t • D) D 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add z.2
  have hγ : HasDerivAt γ (0,D) 0 := (hasDerivAt_const (0:ℝ) z.1).prodMk hJ
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ f.dom :=
    hγ.continuousAt.eventually (f.isOpen.eventually_mem (h₀.symm ▸ hz))
  have hn := ((f.smoothAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hγ h₀.symm
  have hg : HasDerivAt (fun t => f.g z.1 (f.n (γ t)))
      (f.g z.1 (fderiv ℝ f.n z (0,D))) 0 := by
    simpa only [Function.comp_apply,ContinuousLinearMap.zero_apply,zero_add] using
      (hasDerivAt_const (0:ℝ) (f.g z.1)).clm_apply hn
  constructor
  · have hu : HasDerivAt (fun t => f.g z.1 (f.n (γ t)) (f.n (γ t))) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with t ht
      exact f.unit (γ t) ht
    have he := (hg.clm_apply hn).unique hu
    simp only [Function.comp_apply,h₀] at he
    rw [f.sym z hz (f.n z) _] at he
    linarith
  · intro x
    have hx : HasDerivAt (fun t => (γ t).2 x) (D x) 0 := by
      simpa only [map_zero,add_zero] using hJ.clm_apply (hasDerivAt_const (0:ℝ) x)
    have ho : HasDerivAt (fun t => f.g z.1 (f.n (γ t)) ((γ t).2 x)) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with t ht
      exact f.orth (γ t) ht x
    have he := (hg.clm_apply hx).unique ho
    rw [h₀] at he
    exact eq_neg_of_add_eq_zero_left he

theorem dn_unit (hz : z ∈ f.dom) (D : J) :
    f.g z.1 (fderiv ℝ f.n z (0,D)) (f.n z) = 0 :=
  (f.dn_identities hz D).1

theorem dn_orth (hz : z ∈ f.dom) (D : J) (x : X) :
    f.g z.1 (fderiv ℝ f.n z (0,D)) (z.2 x) = -f.g z.1 (f.n z) (D x) :=
  (f.dn_identities hz D).2 x

/-- All vertical variations of the normal follow from the normal covector
paired against the change in the spatial differential. -/
theorem dn_vertical (hz : z ∈ f.dom) (D : J) :
    fderiv ℝ f.n z (0,D) = z.2 (f.up z (-((f.g z.1 (f.n z)).comp D))) := by
  apply f.pair_ext hz
  · rw [f.dn_unit hz,f.sym z hz,f.orth z hz]
  · intro x
    rw [f.dn_orth hz,f.raise z hz]
    rfl

theorem dn_reparam (hz : z ∈ f.dom) (A : X →L[ℝ] X) :
    fderiv ℝ f.n z (0,z.2.comp A) = 0 := by
  rw [f.dn_vertical hz]
  have he : (f.g z.1 (f.n z)).comp (z.2.comp A) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact f.orth z hz (A x)
  rw [he,neg_zero,map_zero,map_zero]

/-- The tilt term has positive sign because g(n,n) = -1. -/
theorem dn_tilt (hz : z ∈ f.dom) (l : Cov) :
    fderiv ℝ f.n z (0,l.smulRight (f.n z)) = z.2 (f.up z l) := by
  rw [f.dn_vertical hz]
  have he : -((f.g z.1 (f.n z)).comp (l.smulRight (f.n z))) = l := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,map_smul,f.unit z hz,smul_eq_mul]
    simp
  rw [he]

end Frame

#print axioms Frame.dn_unit
#print axioms Frame.dn_orth
#print axioms Frame.dn_vertical
#print axioms Frame.dn_reparam
#print axioms Frame.dn_tilt
end ADM.Slice
