import ModularTime.LiftData

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

namespace Crossing

def fit (a u v : ℝ) := 2*(a+u)*(cos u+cos v)-((a+π+v)^2-(a+u)^2)*sin u
def square := Set.Icc (0:ℝ) (π/2)
def small := Set.Icc (0:ℝ) (π/3)
variable {a u v : ℝ}

theorem below (l : π ≤ a) (w : v ∈ square) : 0 < fit a 0 v := by
  have b : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [w.1,pi_pos],w.2⟩
  have g := pi_pos.trans_le l
  simp only [fit,add_zero,cos_zero,sin_zero,mul_zero,sub_zero]
  positivity

theorem above (l : π ≤ a) (w : v ∈ square) : fit a (π/3) v < 0 := by
  have m : 3/4 < sin (π/3) := by
    rw [sin_pi_div_three]
    nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have z : 2 < (a+π+v)-(a+π/3) := by linarith [pi_gt_three,w.1]
  have d : 0 < a+π/3 := by linarith [pi_pos]
  have e : 4*(a+π/3) < (a+π+v)^2-(a+π/3)^2 := by
    nlinarith [mul_pos d (show 0 < (a+π+v)-(a+π/3)-2 by linarith),
      sq_nonneg ((a+π+v)-(a+π/3))]
  rw [fit,cos_pi_div_three]
  nlinarith [mul_lt_mul_of_pos_left m (by linarith : 0 < (a+π+v)^2-(a+π/3)^2),
    mul_le_mul_of_nonneg_left (cos_le_one v) d.le]

theorem derivative (a v u : ℝ) : HasDerivAt (fun x => fit a x v)
    (2*(cos u+cos v)-((a+π+v)^2-(a+u)^2)*cos u) u := by
  have g := (hasDerivAt_id' u).const_add a
  have j := ((g.const_mul 2).mul ((hasDerivAt_cos u).add_const (cos v))).sub
    (((g.pow 2).const_sub ((a+π+v)^2)).mul (hasDerivAt_sin u))
  convert j using 1
  simp only [Pi.pow_apply]
  ring

theorem falling (l : π ≤ a) (w : v ∈ square) :
    StrictAntiOn (fun u => fit a u v) small := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold fit;fun_prop)
  intro x e
  obtain ⟨r,g⟩ := (interior_subset e : x ∈ small)
  have k : 1/2 ≤ cos x := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi r (by linarith [pi_pos]) g
  have m : 8 < (a+π+v)^2-(a+x)^2 := by
    rw [sq_sub_sq]
    have b := w.1
    nlinarith [pi_gt_three,mul_pos (show 0 < (a+π+v)-(a+x)-2 by linarith [pi_gt_three])
      (show 0 < (a+π+v)+(a+x)-4 by linarith [pi_gt_three])]
  rw [(derivative a v x).deriv]
  nlinarith [cos_le_one x,cos_le_one v]

theorem solve (l : π ≤ a) (w : v ∈ square) :
    ∃ u, u ∈ Set.Ioo 0 (π/3) ∧ fit a u v = 0 := by
  have z := intermediate_value_Ioo' (f := fun u => fit a u v)
    (show (0:ℝ) ≤ π/3 by linarith [pi_pos]) (by unfold fit;fun_prop)
  exact z ⟨above l w,below l w⟩

end Crossing

end Bandwidth

end ModularTime.Krylov
end
