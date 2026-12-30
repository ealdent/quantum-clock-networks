import ModularTime.PolyDefect

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def H (x : ℝ) := π/2*(1-cos x)-sin x
def C₀ (k : ℕ) (z : ℝ) := 20*(k:ℝ)^2*((2*k+z)/z)^2

theorem H_le (x : ℝ) : H x ≤ 5 := by
  unfold H
  linarith [pi_lt_four,mul_le_mul_of_nonneg_left (neg_one_le_cos x) pi_pos.le,
    neg_one_le_sin x]

theorem charge (a : 0 ≤ y) (b : y < 1) (j : 0 < z) (k : ℕ) :
    (2*(k:ℝ)+z)^2*(5*(4*(k:ℝ)^2*y)) ≤ C₀ k z * z^2*(y/(1-y)) := by
  have r : y ≤ y/(1-y) := by rw [le_div_iff₀ (by linarith : 0 < 1-y)];nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (show 0 ≤ C₀ k z*z^2 by unfold C₀;positivity))
  unfold C₀
  field_simp
  linarith

theorem trade (a : 0 ≤ y) (b : y < 1) (j : 0 < z) (v : 0 < B) (k : ℕ) :
    (2*(k:ℝ)+z)^2 * H (B*y) ≤ B*loss k z y + C₀ k z*z^2*(y/(1-y)) := by
  have c := charge a b j k
  have h := H_le (B*y)
  have t : H (B*y) ≤ B*y := margolus (by positivity)
  let u := 4*(k:ℝ)^2*y
  have r : 0 ≤ u := by unfold u;positivity
  rcases le_total u 1 with g|g
  · have e := add_le_add (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr g))
      (mul_le_mul_of_nonneg_right h r)
    have d := mul_le_mul_of_nonneg_left e (sq_nonneg (2*(k:ℝ)+z))
    have m := mul_le_mul_of_nonneg_left (near a b j.le g) v.le
    unfold u at d m
    linarith
  have e := mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_right (by norm_num) g))
    (sq_nonneg (2*(k:ℝ)+z))
  exact le_add_of_nonneg_of_le (mul_nonneg v.le (loss_nonneg a b k z)) (e.trans c)

theorem blended {b c y p : ℝ} (h : 0 < b) (v : 0 ≤ c) :
    b*(1-p^2+y)+c*y ≤ (b+c)*(1-((b*p+c)/(b+c))^2+y) := by
  have a : 0 < b+c := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg h.le v) (sq_nonneg (p-1))]

end Joint

end Bandwidth

end ModularTime.Krylov
end
