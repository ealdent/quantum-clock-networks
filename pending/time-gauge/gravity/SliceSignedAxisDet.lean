import SliceSignedPencilRows

/-! # The Hessian determinant includes the inverse square of the signed rate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω]
variable (p : Pencil Ω)

theorem Pencil.radial {t : ℝ} (ht : |t| < 1)
    {G X Y Z T : C(Ω,ℝ)} (hr : p.Rows t G X Y Z T) (ξ : Ω) :
    G ξ = X ξ / p.band.root t ξ := by
  have hp := p.rad_pos ht ξ
  have hr' := p.band.ne ξ
  have hq := Real.sqrt_pos.mpr hp
  rw [hr.speed.2.1,hr.xx]
  change p.band.r ξ * (p.band.widthSq ξ / Real.sqrt (p.rad t ξ)^3) =
    ((p.band.r ξ)^2*p.band.widthSq ξ / p.rad t ξ) / (p.band.r ξ * Real.sqrt (p.rad t ξ))
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem Pencil.determinant {t : ℝ} (ht : |t| < 1)
    {G X Y Z T : C(Ω,ℝ)} (hr : p.Rows t G X Y Z T) (ξ : Ω) :
    T ξ = (X ξ*Z ξ - (Y ξ)^2) / (p.band.root t ξ)^2 := by
  have hp := p.rad_pos ht ξ
  have hr' := p.band.ne ξ
  have hl := p.long_pos ξ
  rw [hr.det,hr.xx,hr.xy,hr.yy,p.speed_sq t ξ hp]
  rw [show p.weight ξ = p.trans ξ/(p.band.r ξ)^2 from rfl]
  field_simp
  ring
#print axioms Pencil.radial
#print axioms Pencil.determinant

end Signed

end ADM.Slice
