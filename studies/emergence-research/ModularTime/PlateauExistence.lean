import ModularTime.AngleCurve

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Crossing
variable {a u v : ℝ}

theorem lower (l : π ≤ a) : alignment a 0 < 0 := by
  obtain ⟨k,_⟩ := solution l (Set.left_mem_Icc.mpr pi_div_two_pos.le)
  have r := k.1
  have b := sin_pos_of_pos_of_lt_pi r (by linarith [k.2,pi_pos])
  have y := pi_pos.trans_le l
  simpa [alignment] using (mul_pos (add_pos y r) b)

theorem upper (l : π ≤ a) : 0 < alignment a (π/2) := by
  obtain ⟨k,_⟩ := solution l (Set.right_mem_Icc.mpr pi_div_two_pos.le)
  have c := cos_pos_of_mem_Ioo (x := angle a (π/2))
    ⟨by linarith [k.1,pi_pos],by linarith [k.2,pi_pos]⟩
  have j := pi_pos.trans_le l
  simpa [alignment] using (mul_pos (show 0 < a+π+π/2 by positivity) c)

theorem cross (l : π ≤ a) (s : sin a = 0) :
    ∃ P : Arc, P.a = a ∧ P.balanced ∧ 0 < P.φ := by
  obtain ⟨v,h,e⟩ := intermediate_value_Ioo pi_div_two_pos.le (continuous_alignment l)
     (show (0:ℝ) ∈ Set.Ioo (alignment a 0) (alignment a (π/2)) from ⟨lower l,upper l⟩)
  obtain ⟨⟨p,r⟩,q⟩ := solution l (Set.Ioo_subset_Icc_self h)
  exact ⟨⟨a,angle a v,v,l,s,p,r.le,h.1.le,h.2,sub_eq_zero.mp q⟩,
    rfl,sub_eq_zero.mp e,h.1⟩

theorem spacing (P : Arc) (h : P.balanced) : P.φ < P.θ := by
  by_contra! e
  have v := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ P.θ by linarith [P.angle,pi_pos]) P.edge.le e
  have c := cos_le_cos_of_nonneg_of_le_pi P.angle.le
    (show P.φ ≤ π by linarith [P.edge,pi_pos]) e
  have j := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos P.gap v P.dpos.le (P.sinpos.trans_le v)
  unfold Arc.balanced at h
  nlinarith [mul_lt_mul_of_pos_right j P.cpositive,
    mul_le_mul_of_nonneg_left c (mul_nonneg P.Tpos.le (P.sinpos.le.trans v))]

end Crossing

end Bandwidth

end ModularTime.Krylov
end
