import ModularTime.Arc

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

theorem ramp (l : 0 ≤ z) (h : z < P.θ) : P.velocity z < 0 := by
  have w : P.θ ≤ π := by linarith [P.small,pi_pos]
  have t := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
    ⟨l,h.le.trans w⟩ ⟨P.angle.le,w⟩ h (hasDerivAt_sin P.θ)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at t
  have q := mul_le_mul_of_nonneg_left t P.radius.le
  have v := mul_lt_mul_of_pos_right P.steep (sub_pos.mpr h)
  have e := P.contact
  unfold d at e
  unfold velocity
  linarith

theorem tail (l : π ≤ z) (h : z ≤ π+P.φ) : P.velocity z < 0 := by
  have a := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr l)
    (show z-π ≤ π by linarith [P.edge,pi_pos])
  rw [sin_sub_pi] at a
  unfold velocity
  linarith [mul_nonpos_of_nonneg_of_nonpos P.radius.le (neg_nonneg.mp a),P.base,pi_pos]

theorem falling (a : P.θ < x) (b : x < y) (c : y ≤ π+P.φ) (l : P.velocity x ≤ 0) :
    P.velocity y < 0 := by
  rcases le_total π y with v|v
  · exact P.tail v c
  have t := strictConcaveOn_sin_Icc.slope_anti_adjacent
    ⟨P.angle.le,by linarith⟩ ⟨by linarith [P.angle],v⟩ a b
  rw [div_lt_div_iff₀ (sub_pos.mpr b) (sub_pos.mpr a)] at t
  have k := mul_lt_mul_of_pos_left t P.radius
  have e := P.contact
  unfold d at e
  unfold velocity at l ⊢
  have w := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (a.le.trans b.le))
  apply neg_of_mul_neg_left _ (sub_nonneg.mpr a.le)
  linear_combination k + w - (y-x)*e

theorem rising (a : P.θ < x) (b : x < y) (c : y ≤ π+P.φ) (l : 0 ≤ P.velocity y) :
    0 < P.velocity x := by
  by_contra! h
  exact (P.falling a b c h).not_ge l

end Arc

end Bandwidth

end ModularTime.Krylov
end
