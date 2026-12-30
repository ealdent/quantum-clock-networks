import ModularTime.ThreeLevels

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

/-- θ and φ parametrize the two interior contacts in a symmetric certificate.
The formulas T and d give the midpoint and half-spacing. -/
structure Arc where
  a : ℝ
  θ : ℝ
  φ : ℝ
  base : π ≤ a
  along : sin a = 0
  angle : 0 < θ
  small : θ ≤ π/3
  right : 0 ≤ φ
  edge : φ < π/2
  fit : 2*(a+θ)*(cos θ+cos φ) = ((a+π+φ)^2-(a+θ)^2)*sin θ

namespace Arc
variable (P : Arc)

def T := P.a+π+P.φ
def d := P.a+P.θ
def R := 2*P.d/sin P.θ
def wall (y : ℝ) := P.d^2-y^2+P.R*(cos P.θ-cos (y-P.a))
def velocity (z : ℝ) := P.R*sin z-2*(P.a+z)

theorem sinpos : 0 < sin P.θ := sin_pos_of_pos_of_lt_pi P.angle (by linarith [P.small,pi_pos])
theorem cosge : 1/2 ≤ cos P.θ := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi P.angle.le (by linarith [pi_pos]) P.small
theorem cpositive : 0 < cos P.φ := cos_pos_of_mem_Ioo ⟨by linarith [P.right,pi_pos],P.edge⟩
theorem dpos : 0 < P.d := by unfold d;linarith [P.angle,P.base,pi_pos]
theorem gap : P.d < P.T := by unfold T d;linarith [P.right,P.small,pi_pos]
theorem Tpos : 0 < P.T := P.dpos.trans P.gap
theorem radius : 0 < P.R := div_pos (by linarith [P.dpos]) P.sinpos
theorem contact : P.R*sin P.θ = 2*P.d := div_mul_cancel₀ _ P.sinpos.ne'
theorem steep : 2 < P.R*cos P.θ := by
  have h : 6 < P.R := by
    rw [R,lt_div_iff₀ P.sinpos,d]
    linarith [P.base,pi_gt_three,P.angle,sin_le_one P.θ]
  nlinarith [P.cosge]

@[simp] theorem middle : P.wall P.d = 0 := by
  simp [wall,d]
@[simp] theorem tip : P.wall P.T = 0 := by
  have b : P.T-P.a = π + P.φ := by unfold T;ring
  rw [wall,b,add_comm π P.φ,cos_add_pi,sub_neg_eq_add,R,div_mul_eq_mul_div]
  have j : 2*P.d*(cos P.θ+cos P.φ) = (P.T^2-P.d^2)*sin P.θ := P.fit
  rw [j,mul_div_cancel_right₀ _ P.sinpos.ne']
  ring

theorem diff (y : ℝ) : HasDerivAt P.wall (P.velocity (y-P.a)) y := by
  have m := ((hasDerivAt_id' y).pow 2).const_sub (P.d^2)
  have e := ((hasDerivAt_id' y).sub_const P.a).cos
  convert m.add ((e.const_sub (cos P.θ)).const_mul P.R) using 1
  unfold velocity
  norm_num
  ring

end Arc

end Bandwidth

end ModularTime.Krylov
end
