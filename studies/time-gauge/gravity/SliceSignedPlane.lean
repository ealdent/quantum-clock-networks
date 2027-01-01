import SliceSignedPlaneHessian

/-! # Determinant identity for a signed plane, including zero mean rate -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

namespace Plane
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Plane Ω)


variable (m : Mean Ω)

/-- The explicit scalar equation agrees locally with the Hessian law in
the uniform norm. Both test functions are realized by actual derivatives. -/
theorem measured_hessian (hl : p.Law m) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w,
      m.avg (p.d x) * m.avg (fderiv ℝ (fderiv ℝ p.d) x v w) =
        m.avg (p.d x * fderiv ℝ (fderiv ℝ p.d) x v w) := by
  filter_upwards [hl,p.second_div,p.second_d] with x h hdiv hmul
  intro v w
  let A := fderiv ℝ (fderiv ℝ p.d) x v w
  have hs := h v w (-A) (-(p.d x * A)) (hdiv v w) fun ξ => by
    change -(p.d x ξ * fderiv ℝ (fderiv ℝ p.d) x v w ξ) = _
    rw [hmul,neg_neg]
  rwa [map_neg,map_neg,mul_neg,neg_inj] at hs

theorem hessian_law (hl : p.Law m) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), HessianLaw m.avg p.d (m.avg ∘ p.d) x := by
  filter_upwards [p.measured_hessian m hl,p.d_smooth] with x h hd
  intro v w
  rw [hessian_comp m.avg (hd.of_le (by norm_num) : ContDiffAt ℝ 2 p.d x)]
  exact h v w

/-- Multiply through by the square of the mean. This avoids dividing by a
possibly vanishing mean when both time orientations occur. -/
theorem det_law (hl : p.Law m) :
    ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ (v w : ℝ × ℝ) (X Y Z J : C(Ω,ℝ)),
      (∀ ξ, X ξ = p.H x v v ξ) → (∀ ξ, Y ξ = p.H x v w ξ) →
      (∀ ξ, Z ξ = p.H x w w ξ) →
      (∀ ξ, J ξ = (X ξ * Z ξ - (Y ξ)^2) / (p.d x ξ)^2) →
      (m.avg (p.d x))^2 * m.avg J = m.avg X * m.avg Z - (m.avg Y)^2 := by
  filter_upwards [(p.hessian_law m hl).eventually_nhds,p.measured_hessian m hl,
    p.second_d,p.Q_pos,p.d_smooth] with x hh hmean hmul hq hd
  intro v w X Y Z J hX hY hZ hJ
  have h₂ := hd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hdet := determinant_read hd (m.avg.contDiff.contDiffAt.comp x hd)
    (m:=m.avg) hh v w
  rw [hessian_comp m.avg h₂,hessian_comp m.avg h₂,hessian_comp m.avg h₂] at hdet
  have ha (a b : ℝ × ℝ) (V : C(Ω,ℝ)) (hV : ∀ ξ, V ξ = p.H x a b ξ) :
      V = -(p.d x * fderiv ℝ (fderiv ℝ p.d) x a b) := by
    ext ξ
    change V ξ = -(p.d x ξ * fderiv ℝ (fderiv ℝ p.d) x a b ξ)
    rw [hV,hmul,neg_neg]
  have he : J =
      fderiv ℝ (fderiv ℝ p.d) x v v * fderiv ℝ (fderiv ℝ p.d) x w w -
        (fderiv ℝ (fderiv ℝ p.d) x v w)^2 := by
    ext ξ
    rw [hJ,ha v v X hX,ha v w Y hY,ha w w Z hZ]
    apply (div_eq_iff (pow_ne_zero 2 (p.d_ne x ξ (hq ξ)))).mpr
    simp only [ContinuousMap.neg_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.pow_apply]
    ring
  rw [he,← hdet,ha v v X hX,ha v w Y hY,ha w w Z hZ,map_neg,map_neg,map_neg,
    ← hmean,← hmean,← hmean]
  ring

#print axioms measured_hessian
#print axioms hessian_law
#print axioms det_law
end Plane
end ADM.Slice.Signed
