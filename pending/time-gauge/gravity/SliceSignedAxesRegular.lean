import SliceSignedAxesBase

/-! # The transverse numerator vanishes at every upper maximizer -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {p : Plane Ω} {m : Mean Ω} {v w : ℝ × ℝ} (a : p.Axes m v w)

theorem Plane.Axes.regular : a.pencil.Regular m := by
  refine ⟨⟨fun ξ => (a.pencil.pos ξ).trans (a.pencil.band.gap ξ),a.pencil.cap,?_⟩,?_⟩
  · obtain ⟨ξ,hξ,he⟩ := a.hit
    exact ⟨ξ,hξ,(a.upper hξ).trans he⟩
  intro ξ hξ ht
  rw [a.upper hξ] at ht
  have hs := p.pos v a.left ξ
  have hp := Real.sqrt_pos.mpr hs
  have hs' := Real.sq_sqrt hs.le
  have hh := a.tangent ξ hξ ht
  have hg : p.c w ξ * Real.sqrt (p.M v v ξ) = -p.M v w ξ := by
    field_simp at hh
    linarith
  change (p.r ξ)^2 * p.M v w ξ + (p.r ξ)^2 *
    (p.M v v ξ * p.c w ξ - p.M v w ξ * p.c v ξ) = 0
  rw [show p.c v ξ = 1-Real.sqrt (p.M v v ξ) by linarith only [ht]]
  linear_combination (p.r ξ)^2 * Real.sqrt (p.M v v ξ) * hg -
    (p.r ξ)^2 * p.c w ξ * hs'

theorem Plane.Axes.width {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.band.widthSq ξ = p.M v v ξ := by
  change ((a.pencil.band.a ξ - a.pencil.band.b ξ)/2)^2 = _
  rw [a.upper hξ,a.lower hξ]
  convert Real.sq_sqrt (p.pos v a.left ξ).le using 1
  ring

theorem Plane.Axes.rad_eq (t : ℝ) {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.rad t ξ = p.Q (t • v) ξ := by
  change q (a.pencil.band.a ξ) (a.pencil.band.b ξ) t = _
  rw [q,a.upper hξ,a.lower hξ,p.Q_apply]
  simp only [map_smul, ContinuousLinearMap.smul_apply, ContinuousMap.smul_apply,smul_eq_mul]
  linear_combination -t^2 * Real.sq_sqrt (p.pos v a.left ξ).le

theorem Plane.Axes.root_eq (t : ℝ) {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.band.root t ξ = p.d (t • v) ξ := by
  change p.r ξ * Real.sqrt (a.pencil.rad t ξ) = _
  rw [a.rad_eq t hξ,p.d_apply]
#print axioms Plane.Axes.regular
#print axioms Plane.Axes.width
#print axioms Plane.Axes.rad_eq
#print axioms Plane.Axes.root_eq

end Signed

end ADM.Slice
