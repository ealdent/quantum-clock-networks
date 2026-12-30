import ModularTime.EdgeDrop

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def fee (k : ℕ) := 80*(k:ℝ)^2

theorem fee_charge {u v : ℝ} (g : 0 ≤ u) (l : u ≤ 4*(k:ℝ)^2*v)
    (m : u ≤ 3*(1-((soften k).eval y)^2)) (z : ℝ) :
    (2*(k:ℝ)+z)^2*(5*u) ≤ fee k*(1-((soften k).eval y)^2+z^2*v) := by
  unfold fee
  linarith [mul_le_mul_of_nonneg_left m (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left l (sq_nonneg z),
    mul_nonneg (sq_nonneg (2*(k:ℝ)-3*z)) g]

theorem soft_drop (k0 : 0 < k) (a : 0 ≤ y) (b : y ≤ 1) :
    min (4*(k:ℝ)^2*y) 1 ≤ 3*(1-((soften k).eval y)^2) := by
  rcases le_total (4*(k:ℝ)^2*y) 1 with h|h
  · exact (min_le_left _ _).trans (soft_low k0 a h)
  exact (min_le_right _ _).trans (soft_high k0 b h)

theorem h_pair (a : 0 ≤ y) (b : y < 1) (j : 0 ≤ z) (v : 0 < B) (k : ℕ) :
    (2*(k:ℝ)+z)^2 * H (B*y) ≤ B*loss k z y+
      (2*(k:ℝ)+z)^2*(5*min (4*(k:ℝ)^2*y) 1) := by
  have h := H_le (B*y)
  have t : H (B*y) ≤ B*y := margolus (by positivity)
  let u := 4*(k:ℝ)^2*y
  have r : 0 ≤ u := by unfold u;positivity
  rcases le_total u 1 with g|g
  · rw [min_eq_left g]
    have e := add_le_add (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr g))
      (mul_le_mul_of_nonneg_right h r)
    have d := mul_le_mul_of_nonneg_left e (sq_nonneg (2*(k:ℝ)+z))
    have m := mul_le_mul_of_nonneg_left (near a b j g) v.le
    unfold u at d m
    linarith
  rw [min_eq_right g,mul_one]
  exact le_add_of_nonneg_of_le (mul_nonneg v.le (loss_nonneg a b k z))
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem soft_trade (a : 0 ≤ y) (b : y < 1) (j : 0 ≤ z) (v : 0 < B) (k0 : 0 < k) :
    (2*(k:ℝ)+z)^2 * H (B*y) ≤ B*loss k z y +
      fee k*(1-((soften k).eval y)^2+z^2*(y/(1-y))) := by
  have r : y ≤ y/(1-y) := by rw [le_div_iff₀ (by linarith : 0 < 1-y)];nlinarith
  exact (h_pair a b j v k).trans (add_le_add le_rfl (fee_charge
    (le_min (by positivity) zero_le_one)
    ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left r (by positivity)))
    (soft_drop k0 a b.le) z))

theorem combine {b c y p r : ℝ} (h : 0 < b) (v : 0 ≤ c) :
    b*(1-p^2+y)+c*(1-r^2+y) ≤ (b+c)*(1-((b*p+c*r)/(b+c))^2+y) := by
  have a : 0 < b+c := by positivity
  field_simp
  nlinarith [mul_nonneg (mul_nonneg h.le v) (sq_nonneg (p-r))]

end Joint

end Bandwidth

end ModularTime.Krylov
end
