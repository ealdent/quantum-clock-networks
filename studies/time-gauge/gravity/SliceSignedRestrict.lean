import SliceSignedAxisFormula
import SliceSignedOperator

/-! # Radial characteristic readings of a two-dimensional tilt family -/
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
variable {p : Plane Ω} {b : Band Ω} {v : ℝ × ℝ}

structure Restricts (p : Plane Ω) (v : ℝ × ℝ) (b : Band Ω) : Prop where
  rate : ∀ ξ, b.r ξ = p.r ξ
  mid : ∀ ξ, b.mid ξ = p.c v ξ
  width : ∀ ξ, b.widthSq ξ = p.M v v ξ

variable (h : Restricts p v b)
include h

theorem Restricts.quad (t : ℝ) (ξ : Ω) :
    p.Q (t • v) ξ = q (b.a ξ) (b.b ξ) t := by
  rw [p.line_Q,← h.mid,← h.width]
  change (1 - (b.a ξ + b.b ξ) / 2 * t) ^ 2 -
    ((b.a ξ - b.b ξ) / 2)^2 * t^2 = (1-b.a ξ*t)*(1-b.b ξ*t)
  ring

theorem Restricts.root (t : ℝ) : b.root t = p.d (t • v) := by
  ext ξ
  rw [p.d_apply,h.quad,← h.rate]
  rfl

theorem Restricts.raised (t : ℝ) (ξ : Ω) (hp : 0 < p.Q (t • v) ξ) :
    p.H (t • v) v v ξ = (b.r ξ)^2 *
      (halfSq (b.a ξ) (b.b ξ) / q (b.a ξ) (b.b ξ) t) := by
  rw [Plane.H,p.line_B,line_long hp (p.line_Q v t ξ),h.quad,← h.rate,← h.width,
    mul_div_assoc]
  rfl

theorem Restricts.divided (t : ℝ) (ξ : Ω) (hp : 0 < p.Q (t • v) ξ) :
    p.H (t • v) v v ξ / p.d (t • v) ξ =
    b.r ξ * (halfSq (b.a ξ) (b.b ξ) / (Real.sqrt (q (b.a ξ) (b.b ξ) t))^3) := by
  rw [h.raised t ξ hp,p.d_apply,h.quad,← h.rate]
  rw [h.quad] at hp
  have hn := b.ne ξ
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]
#print axioms Restricts.quad
#print axioms Restricts.root
#print axioms Restricts.raised
#print axioms Restricts.divided

end Signed

end ADM.Slice
