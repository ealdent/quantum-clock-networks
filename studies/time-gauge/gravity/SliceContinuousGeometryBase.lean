import SliceContinuousMeterBase

/-! # Two continuous symbols produced by one common nonzero tilt -/
noncomputable section
namespace ADM.Slice.ContinuousMeter

/-- The original directional inverse-metric entry and the normalized symbols
that will be tested in this order, f on the left and g on the right. -/
structure Tilt (Ω : Type) [TopologicalSpace Ω] where
  m : C(Ω,ℝ)
  t : ℝ
  ht : t ≠ 0
  f : C(Ω,ℝ)
  g : C(Ω,ℝ)
  a : ℝ
  ha : 0 < a
  range : ∀ ω, f ω ∈ Set.Icc a 1
  square : ∀ ω, (f ω)^2 = 1 - t^2 * m ω
  curve : ∀ ω, g ω = ((f ω)^2 - 1) / (f ω)^3

variable {Ω : Type} [TopologicalSpace Ω]

theorem Tilt.pos (r : Tilt Ω) (ω : Ω) : 0 < r.f ω :=
  r.ha.trans_le (r.range ω).1

theorem Tilt.le_one (r : Tilt Ω) (ω : Ω) : r.f ω ≤ 1 :=
  (r.range ω).2

#print axioms Tilt.pos
#print axioms Tilt.le_one
end ADM.Slice.ContinuousMeter
