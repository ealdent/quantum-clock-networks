import Frontiers.path_capacity.extensions.GaussianPair

namespace ClockStationary
open Real Finset
noncomputable section

theorem loss {s v y : ℝ} (hs : 0 ≤ s) (lo : 1/2 ≤ v) (hi : v ≤ 1)
    (h : (1+s)*v ≤ y) :
    s/(2*(1+4*s)) ≤ G v - G y := by
  have p : 0 ≤ v := by linarith
  have k : 4*s*v^2 ≤ 2*(y^2-v^2) := by
    have b := pow_le_pow_left₀ (show 0 ≤ (1+s)*v by positivity) h 2
    nlinarith only [b,sq_nonneg (s*v)]
  have r := mul_le_mul_of_nonneg_right (add_le_add_right k 1 |>.trans
    (Real.add_one_le_exp (2*(y^2-v^2)))) (positive y).le
  have eq : exp (2*(y^2-v^2)) * G y = G v := by
    rw [G,G,← exp_add]; congr 1;ring
  rw [eq] at r
  have b : 0 ≤ G v - G y := sub_nonneg.mpr (down p (by nlinarith))
  have c := mul_le_mul_of_nonneg_left (weight lo hi) hs
  have d := mul_nonneg (mul_nonneg hs (show 0 ≤ 1-v^2 by nlinarith)) b
  rw [div_le_iff₀ (by positivity : 0 < 2*(1+4*s))]
  linarith only [d,r,c]

theorem two {s x y : ℝ} (hs : 0 ≤ s) (gap : 1+s ≤ |x-y|) :
    G x + G y + s/(2*(1+4*s)) ≤ peak := by
  wlog h : |x| ≤ |y| generalizing x y
  · rw [add_comm (G x)]
    rw [abs_sub_comm] at gap
    exact this gap (le_of_not_ge h)
  let r := |x|+|y|
  have a : 1+s ≤ r := gap.trans (abs_sub x y)
  have b : 0 < r := by linarith
  let u := |x|/r
  let v := |y|/r
  have e : u+v = 1 := by unfold u v;rw [← add_div]; exact div_self b.ne'
  have t : u ≤ v := div_le_div_of_nonneg_right h b.le
  have hp : 0 ≤ u := div_nonneg (abs_nonneg _) b.le
  have q : u ≤ |x| := div_le_self (abs_nonneg x) (by linarith : 1 ≤ r)
  have hy : (1+s)*v ≤ |y| := by
    calc
      _ ≤ r*v := mul_le_mul_of_nonneg_right a (by linarith)
      _ = _ := mul_div_cancel₀ _ b.ne'
  rw [← radial x,← radial y]
  linarith only [down hp q,split e,loss hs (by linarith : 1/2 ≤ v) (by linarith) hy]

end
end ClockStationary
