import Frontiers.path_capacity.extensions.DampedOptimum

/-! In the entire open interval where the kept fraction costs accuracy, one mixed qubit beats every pure orbit at the same calibrated marginal rule and angular length. A closed-form example keeps eight out of eleven trials on average. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

variable {x L q : ℝ}

namespace Fit
variable (H : Fit L q x)
include H

theorem interior (u : q < 1) (a : 1 < q*(1+cos L)) :
    L < x ∧ x < π/2 ∧ q*(1+(L/x)*cos x) = 1 := by
  have n : x ≠ L := fun h => a.not_ge (H.sender.mp h)
  have e := le_antisymm H.ok (H.edge.resolve_left n)
  refine ⟨lt_of_le_of_ne H.length n.symm,H.hi.eq_or_lt.resolve_left ?_,e⟩
  intro t
  rw [t,cos_pi_div_two,mul_zero,add_zero,mul_one] at e
  exact u.ne e

theorem better (u : q < 1) (a : 1 < q*(1+cos L)) :
    ChosenDate.best L q < bound L x := by
  obtain ⟨l,b,t⟩ := H.interior u a
  have p := H.keep
  have v := H.length.trans H.hi
  have y := valid H.lo.le v p u.le
  have h : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [H.pos,pi_pos],b⟩
  have m := mul_lt_of_lt_one_left h ((div_lt_one H.pos).mpr l)
  have n : 1 < q*(1+cos x) :=
    t.ge.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_left m 1) p)
  have z : x < step L q := by
    by_contra! k
    have w := cos_le_cos_of_nonneg_of_le_pi y.pos.le (by linarith [pi_pos]) k
    exact n.not_ge ((mul_le_mul_of_nonneg_left (add_le_add_left w 1) p.le).trans y.prepare)
  rw [best,min_eq_left v]
  have w := mul_lt_mul_of_pos_left (gain_falls H.pos z y.hi) H.lo
  simp only [bound]
  linarith only [w]

end Fit

theorem strict (l : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q < 1)
    (a : 1 < q*(1+cos L)) :
    ∃ z, optimum L q z ∧ ChosenDate.best L q < z := by
  obtain ⟨x,H⟩ := exists_fit l v p u.le
  exact ⟨_,H.maximum,H.better u a⟩

theorem quarter :
    optimum (π/4) (8/11) (1/2 + 3*√3/16) ∧
    ChosenDate.best (π/4) (8/11) < 1/2 + 3*√3/16 := by
  have e : (8/11)*(1+(π/4)/(π/3)*cos (π/3)) = 1 := by
    rw [cos_pi_div_three]
    field_simp
    ring
  have H : Fit (π/4) (8/11) (π/3) :=
    ⟨by positivity,by norm_num,by linarith [pi_pos],by linarith [pi_pos],e.le,Or.inr e.ge⟩
  have a : 1 < (8/11)*(1+cos (π/4)) := by
    rw [cos_pi_div_four]
    nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have z : bound (π/4) (π/3) = 1/2 + 3*√3/16 := by
    rw [bound,gain,sin_pi_div_three]
    field_simp
    ring
  rw [← z]
  exact ⟨H.maximum,H.better (by norm_num) a⟩

end
end MixedDate
