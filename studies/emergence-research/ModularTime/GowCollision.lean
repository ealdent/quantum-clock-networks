import ModularTime.GowEndpoints

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-! The second and fourth coefficients can coincide even for two
positive resonant durations. Parametrize x²-y²=L² by x±y=L w^∓¹. -/
namespace Collision

def W (r : ℝ) := (2-r^3)/(r^3*(2*r-1))
def test (r : ℝ) := (5*r^2*(r^2+1)*√(W r)+118*r^2)*W r

theorem value : ∃ r : ℝ, 1 < r ∧ r ≤ 6/5 ∧ test r=108 := by
  have h : ContinuousOn test (Icc 1 (6/5)) := by
    have f : ContinuousOn W (Icc 1 (6/5)) := by
      unfold W
      apply ContinuousOn.div <;> try fun_prop
      intro r hr
      have a : 0 < r := by linarith [hr.1]
      have b : 0 < 2*r-1 := by linarith [hr.1]
      exact (mul_pos (pow_pos a _) b).ne'
    exact ((continuousOn_const.mul (continuousOn_id.pow 2) |>.mul
      ((continuousOn_id.pow 2).add continuousOn_const) |>.mul f.sqrt).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).mul f
  have a : test 1=128 := by norm_num [test,W]
  have b : test (6/5) ≤ 108 := by
    have p : √(W (6/5)) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num [W])
    unfold test W at *
    norm_num at p ⊢
    linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 6/5 by norm_num) h
    (show (108:ℝ) ∈ Icc (test (6/5)) (test 1) from ⟨b,by linarith⟩)
  exact ⟨r,hr.1.lt_of_ne (by intro e; rw [← e] at he; linarith),hr.2,he⟩

theorem choose_ratio :
    ∃ r w : ℝ, 1 < r ∧ 0 < w ∧ w < 1 ∧ r*w < 1 ∧
      (r*w)^3*(1-w^4)=2*w^3*(1-(r*w)^4) ∧
      5*r^4*w^6+5*r^2*w^6+118*r^2*w^4=108 := by
  obtain ⟨r,p,b,t⟩ := value
  have u : 0 < r := by linarith
  have c : 0 < 2*r-1 := by linarith
  have n : 0 < 2-r^3 := by
    have := pow_le_pow_left₀ u.le b 3
    linarith
  have q : 0 < W r := div_pos n (mul_pos (pow_pos u _) c)
  let w := √(√(W r))
  have e : w^2=√(W r) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have d : w^4=W r := by rw [show w^4=(w^2)^2 by ring,e,Real.sq_sqrt q.le]
  have a : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr q)
  have l : r*w<1 := by
    have g : (r*w)^4<1 := by
      rw [mul_pow,d,W,← mul_div_assoc,div_lt_iff₀ (by positivity)]
      have z : 1 < r^4 := one_lt_pow₀ p (by decide)
      nlinarith only [mul_pos (pow_pos u 3) (sub_pos.mpr z)]
    exact lt_of_not_ge fun y => (not_lt_of_ge (one_le_pow₀ y)) g
  have v : w < r*w := lt_mul_of_one_lt_left a p
  refine ⟨r,w,p,a,v.trans l,l,?_,?_⟩
  · have z : w^4*(r^3*(2*r-1))=2-r^3 := by
      rw [d,W,div_mul_cancel₀ _ (by positivity)]
    linear_combination w^3*z
  · unfold test at t
    rw [← d,show √(w^4)=w^2 by rw [← d] at e; exact e.symm] at t
    linarith only [t]
end Collision
end ModularTime.Gowdy

