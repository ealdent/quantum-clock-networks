import SliceSignedPencil

/-! # Continuous rows and positivity on the open line -/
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

theorem Pencil.exists_rows {t : ℝ} (ht : |t| < 1) :
    ∃ G X Y Z T : C(Ω,ℝ), p.Rows t G X Y Z T := by
  have hn : ∀ ξ, p.rad t ξ ≠ 0 := fun ξ => (p.rad_pos ht ξ).ne'
  let G : C(Ω,ℝ) := ⟨fun ξ => p.band.r ξ *
    (p.band.widthSq ξ / (Real.sqrt (p.rad t ξ))^3),
    p.band.r.continuous.mul (p.band.widthSq.continuous.div ((p.rad t).continuous.sqrt.pow 3)
      fun ξ => pow_ne_zero _ (Real.sqrt_pos.2 (p.rad_pos ht ξ)).ne')⟩
  let X : C(Ω,ℝ) := ⟨fun ξ => p.long ξ / p.rad t ξ,
    p.long.continuous.div (p.rad t).continuous hn⟩
  let Y : C(Ω,ℝ) := ⟨fun ξ => p.line t ξ / p.rad t ξ,
    (p.line t).continuous.div (p.rad t).continuous hn⟩
  let Z : C(Ω,ℝ) := ⟨fun ξ => p.trans ξ + (p.line t ξ)^2 / (p.long ξ*p.rad t ξ),
    p.trans.continuous.add (((p.line t).continuous.pow 2).div
      (p.long.continuous.mul (p.rad t).continuous)
      fun ξ => mul_ne_zero (p.long_pos ξ).ne' (hn ξ))⟩
  let T : C(Ω,ℝ) := ⟨fun ξ => p.long ξ*p.weight ξ / (p.rad t ξ)^2,
    (p.long.continuous.mul p.weight.continuous).div ((p.rad t).continuous.pow 2)
      fun ξ => pow_ne_zero _ (hn ξ)⟩
  refine ⟨G,X,Y,Z,T,⟨fun _ => rfl,fun _ => rfl,?_⟩,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl⟩
  intro ξ
  change p.long ξ / p.rad t ξ = _
  rw [p.long_apply,mul_div_assoc]
  rfl

theorem Pencil.speed_sq (t : ℝ) (ξ : Ω) (hp : 0 < p.rad t ξ) :
    (p.band.root t ξ)^2 = (p.band.r ξ)^2*p.rad t ξ := by
  change (p.band.r ξ * Real.sqrt (p.rad t ξ))^2 = _
  rw [mul_pow,Real.sq_sqrt hp.le]

theorem Pencil.speed_ne (t : ℝ) (ξ : Ω) (hp : 0 < p.rad t ξ) :
    p.band.root t ξ ≠ 0 :=
  mul_ne_zero (p.band.ne ξ) (Real.sqrt_pos.2 hp).ne'
#print axioms Pencil.exists_rows
#print axioms Pencil.speed_sq
#print axioms Pencil.speed_ne

end Signed

end ADM.Slice
