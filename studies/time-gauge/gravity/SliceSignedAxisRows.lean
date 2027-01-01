import SliceSignedAxesRegular
import SliceSignedAxisFormula

/-! # Identifying all three metric rows on support -/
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

theorem Plane.Axes.long_eq {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.long ξ = (p.r ξ)^2 * p.M v v ξ := by
  change (p.r ξ)^2 * a.pencil.band.widthSq ξ = _
  rw [a.width hξ]

theorem Plane.Axes.line_eq (t : ℝ) (ξ : Ω) :
    a.pencil.line t ξ = (p.r ξ)^2*p.M v w ξ +
      (p.r ξ)^2*(p.M v v ξ*p.c w ξ-p.M v w ξ*p.c v ξ)*t :=
  a.pencil.line_apply t ξ

theorem Plane.Axes.trans_eq (ξ : Ω) :
    a.pencil.trans ξ = (p.r ξ)^2*(p.M w w ξ-(p.M v w ξ)^2/p.M v v ξ) := rfl

theorem Plane.Axes.rows_eq {t : ℝ} (ht : |t| < 1) {G X Y Z T : C(Ω,ℝ)}
    (hr : a.pencil.Rows t G X Y Z T) {ξ : Ω} (hξ : ξ ∈ m.support) :
    X ξ = p.H (t • v) v v ξ ∧
    Y ξ = p.H (t • v) v w ξ ∧
    Z ξ = p.H (t • v) w w ξ := by
  have hp := a.pencil.rad_pos ht ξ
  rw [a.rad_eq _ hξ] at hp
  rw [hr.xx,hr.xy,hr.yy,a.rad_eq _ hξ,a.long_eq hξ,a.line_eq,a.trans_eq]
  simp only [Plane.H,p.line_B]
  exact ⟨(line_long hp (p.line_Q v t ξ)).symm,
    (line_off hp (p.line_Q v t ξ)).symm,
    (line_trans hp (p.line_Q v t ξ) (p.ne ξ) (p.pos v a.left ξ)).symm⟩

#print axioms Plane.Axes.long_eq
#print axioms Plane.Axes.line_eq
#print axioms Plane.Axes.trans_eq
#print axioms Plane.Axes.rows_eq

end Signed

end ADM.Slice
