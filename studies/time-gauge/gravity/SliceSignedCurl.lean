import SliceSignedCurlRead
import Mathlib.Topology.ContinuousMap.Compact

/-! # Saint-Venant determinant compatibility for continuous scalar readings -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {x : W}
    {f g : W → A}


theorem hessian_comp {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
    (m : A →L[ℝ] B) (hf : ContDiffAt ℝ 2 f x) (v w : W) :
    fderiv ℝ (fderiv ℝ (m ∘ f)) x v w = m (fderiv ℝ (fderiv ℝ f) x v w) := by
  have hF : ContDiffAt ℝ 2 (m ∘ f) x := m.contDiff.contDiffAt.comp x hf
  have he : ∀ᶠ y in 𝓝 x, along w (m ∘ f) y = m (along w f y) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact along_read m (hy.differentiableAt (by norm_num))
      (Eventually.of_forall fun _ => rfl) w
  rw [← along_along hF,← along_along hf]
  exact along_read m
    ((along_smooth hf (m:=1) (by norm_num) w).differentiableAt le_rfl) he v

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {U : Set W} {d : W → C(Ω,ℝ)}

/-- On an open patch it suffices to assume three continuous derivatives.
The parameter space need not be finite-dimensional. -/
theorem saint_venant (m : C(Ω,ℝ) →L[ℝ] ℝ) (hu : IsOpen U) (hd : ContDiffOn ℝ 3 d U)
    (hl : ∀ y ∈ U, ∀ a b : W, m (d y) * fderiv ℝ (fderiv ℝ (m ∘ d)) y a b =
      m (d y * fderiv ℝ (fderiv ℝ d) y a b))
    (hx : x ∈ U) (v w : W) :
    fderiv ℝ (fderiv ℝ (m ∘ d)) x v v * fderiv ℝ (fderiv ℝ (m ∘ d)) x w w -
      (fderiv ℝ (fderiv ℝ (m ∘ d)) x v w)^2 =
    m (fderiv ℝ (fderiv ℝ d) x v v * fderiv ℝ (fderiv ℝ d) x w w -
      (fderiv ℝ (fderiv ℝ d) x v w)^2) := by
  have hh := hd.contDiffAt (hu.mem_nhds hx)
  exact determinant_read hh (m.contDiff.contDiffAt.comp x hh)
    (m:=m) (by filter_upwards [hu.mem_nhds hx] with y hy; exact hl y hy) v w

theorem determinant (m : C(Ω,ℝ) →L[ℝ] ℝ) (hu : IsOpen U) (hd : ContDiffOn ℝ 4 d U)
    (hl : ∀ y ∈ U, ∀ a b : W, m (d y) * fderiv ℝ (fderiv ℝ (m ∘ d)) y a b =
      m (d y * fderiv ℝ (fderiv ℝ d) y a b))
    (hx : x ∈ U) (v w : W) :
    fderiv ℝ (fderiv ℝ (m ∘ d)) x v v * fderiv ℝ (fderiv ℝ (m ∘ d)) x w w -
      (fderiv ℝ (fderiv ℝ (m ∘ d)) x v w)^2 =
    m (fderiv ℝ (fderiv ℝ d) x v v * fderiv ℝ (fderiv ℝ d) x w w -
      (fderiv ℝ (fderiv ℝ d) x v w)^2) :=
  saint_venant m hu (hd.of_le (by norm_num)) hl hx v w

/-- The covariance of two pure second derivatives equals the variance
of the mixed derivative. Positivity is unnecessary for the identity. -/
theorem covariance (m : C(Ω,ℝ) →L[ℝ] ℝ) (hu : IsOpen U) (hd : ContDiffOn ℝ 3 d U)
    (hl : ∀ y ∈ U, ∀ a b : W, m (d y) * m (fderiv ℝ (fderiv ℝ d) y a b) =
      m (d y * fderiv ℝ (fderiv ℝ d) y a b))
    (hx : x ∈ U) (v w : W) :
    let H := fderiv ℝ (fderiv ℝ d) x
    m (H v v * H w w) - m (H v v) * m (H w w) =
      m ((H v w)^2) - (m (H v w))^2 := by
  have h₂ (y : W) (hy : y ∈ U) : ContDiffAt ℝ 2 d y :=
    (hd.contDiffAt (hu.mem_nhds hy)).of_le (by norm_num)
  have he := saint_venant m hu hd (fun y hy a b => by
    rw [hessian_comp m (h₂ y hy),hl y hy]) hx v w
  rw [hessian_comp m (h₂ x hx),hessian_comp m (h₂ x hx),hessian_comp m (h₂ x hx),
    map_sub] at he
  dsimp only
  linarith only [he]

#print axioms hessian_comp
#print axioms saint_venant
#print axioms determinant
#print axioms covariance
end ADM.Slice.Signed
