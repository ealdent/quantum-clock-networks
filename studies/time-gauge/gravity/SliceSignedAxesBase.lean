import SliceSignedAxes

/-! # Keeping the characteristic normalization exact on the support -/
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

def Plane.trim (p : Plane Ω) (v : ℝ × ℝ) (f : C(Ω,ℝ)) : C(Ω,ℝ) :=
  ⟨fun ξ => f ξ / max 1 (p.hi v ξ), f.continuous.div
    (continuous_const.max (p.hi v).continuous) fun _ =>
      (lt_max_of_lt_left zero_lt_one).ne'⟩

include a in
theorem Plane.Axes.trim_eq (f : C(Ω,ℝ)) {ξ : Ω} (hξ : ξ ∈ m.support) :
    p.trim v f ξ = f ξ := by
  change f ξ / max 1 (p.hi v ξ) = _
  rw [max_eq_left (a.cap ξ hξ),div_one]

def Plane.Axes.band : Band Ω where
  r := p.r
  ne := p.ne
  a := p.trim v (p.hi v)
  b := p.trim v (p.lo v)
  gap := fun ξ => (div_lt_div_iff_of_pos_right
    (show 0 < max 1 (p.hi v ξ) from lt_max_of_lt_left one_pos)).mpr (a.gap ξ)

def Plane.Axes.pencil : Pencil Ω where
  band := a.band
  pos := fun ξ => div_pos (a.lo ξ) (lt_max_of_lt_left zero_lt_one)
  cap := fun ξ => (div_le_iff₀ (lt_max_of_lt_left
    (show (0:ℝ) < 1 from zero_lt_one))).mpr (by rw [one_mul]; exact le_max_right _ _)
  off := p.r^2 * (p.M v w)
  slope := p.r^2 * (p.M v v * p.c w - p.M v w * p.c v)
  trans := ⟨fun ξ => (p.r ξ)^2 * (p.M w w ξ - (p.M v w ξ)^2 / p.M v v ξ),
    (p.r.continuous.pow 2).mul ((p.M w w).continuous.sub
      (((p.M v w).continuous.pow 2).div (p.M v v).continuous
        fun ξ => (p.pos v a.left ξ).ne'))⟩
  good := fun ξ => by
    change 0 < (p.r ξ)^2 * (p.M w w ξ - (p.M v w ξ)^2 / p.M v v ξ)
    apply mul_pos (sq_pos_of_ne_zero (p.ne ξ))
    rw [sub_pos, div_lt_iff₀ (p.pos v a.left ξ),mul_comm]
    exact sub_pos.mp (a.det ξ)

theorem Plane.Axes.upper {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.band.a ξ = p.c v ξ + Real.sqrt (p.M v v ξ) :=
  a.trim_eq (p.hi v) hξ

theorem Plane.Axes.lower {ξ : Ω} (hξ : ξ ∈ m.support) :
    a.pencil.band.b ξ = p.c v ξ - Real.sqrt (p.M v v ξ) :=
  a.trim_eq (p.lo v) hξ
#print axioms Plane.Axes.trim_eq
#print axioms Plane.Axes.upper
#print axioms Plane.Axes.lower

end Signed

end ADM.Slice
