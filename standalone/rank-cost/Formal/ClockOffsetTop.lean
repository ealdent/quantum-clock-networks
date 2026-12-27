import Formal.ClockOffsetResolution

/-!
Positive magnitudes of the alternating mode when both
settings and the initial device are orthogonal to their
requested states. This will fix the largest penalty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

def highPolynomial (x : ℝ) := x^3-8*x^2+13*x-4
structure Top where
  level : ℝ
  r : ℝ
  a : ℝ
  c : ℝ
  e : ℝ
  low : 5917285993093533/10^15 ≤ level
  high : level ≤ 5917285993093534/10^15
  equation : highPolynomial level = 0
  root : 5*r+2*a = level*r
  side : 3*a+r+c = level*a
  join : 3*c+2*a+e = level*c
  endpt : e+c = level*e
  root_pos : 0 < r
  side_pos : 0 < a
  join_pos : 0 < c
  end_pos : 0 < e

theorem top_exists : Nonempty Top := by
  have f := intermediate_value_Icc (a:=(5917285993093533:ℝ)/10^15)
    (b:=5917285993093534/10^15) (f:=highPolynomial) (by norm_num)
    (by unfold highPolynomial;fun_prop)
  obtain ⟨t,⟨h,k⟩,g⟩ := f (show (0:ℝ) ∈ Set.Icc _ _ by
    constructor <;> norm_num [highPolynomial])
  have a : 0 < t-5 := by linarith
  have b : 0 < (t-3)*(t-5)-2 := by nlinarith [sq_nonneg (t-59/10)]
  have c : 0 < t-1 := by linarith
  refine ⟨⟨t,2,t-5,(t-3)*(t-5)-2,((t-3)*(t-5)-2)/(t-1),h,k,g,?_,?_,?_,?_,
    by norm_num,a,b,div_pos b c⟩⟩
  · ring
  · ring
  · field_simp
    unfold highPolynomial at g
    linear_combination (4-t)*g
  field_simp
  ring

namespace Top
variable (p : Top)
theorem root_id : 3+(1+p.a/p.r)+(1+p.a/p.r) = p.level := by
  have := p.root_pos
  field_simp
  linarith [p.root]
theorem side_id : 1+(1+p.r/p.a)+(1+p.c/p.a) = p.level := by
  have := p.side_pos
  field_simp
  linarith [p.side]
theorem join_id : (1+p.a/p.c)+(1+p.a/p.c)+(1+p.e/p.c) = p.level := by
  have := p.join_pos
  field_simp
  linarith [p.join]
theorem end_id : 1+p.c/p.e = p.level := by
  have := p.end_pos
  field_simp
  linarith [p.endpt]

theorem identity :
    3*p.r^2+2*p.a^2+2*(p.a+p.r)^2+2*(p.c+p.a)^2+(p.e+p.c)^2 =
    p.level*(p.r^2+2*p.a^2+p.c^2+p.e^2) := by
  linear_combination p.r*p.root + 2*p.a*p.side + p.c*p.join + p.e*p.endpt
end Top

end ClockNetwork.Offset
