import ModularTime.AreaHistoryInstant

/-! Average over the angular origin. Distinct positive harmonics
lose their mixed terms. In a single doublet both real squares
retain exactly one half, with zero sine-cosine term. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Real MeasureTheory
set_option maxHeartbeats 1250000

def avg (f : ℝ → ℝ) := (∫ x in (0:ℝ)..(2*π), f x)/(2*π)

theorem avg_cos (r : ℤ) :
    avg (fun x => cos (r*x)) = if r = 0 then 1 else 0 := by
  unfold avg
  split_ifs with h
  · simp only [h,Int.cast_zero,zero_mul,cos_zero,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one,div_self (by positivity : 2*π ≠ 0)]
  · have hr : (r:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left cos hr,integral_cos,mul_zero,sin_zero]
    have he : sin (r*(2*π)) = 0 := by
      simpa [mul_assoc] using sin_int_mul_pi (r*2)
    simp [he]

theorem avg_sin (r : ℤ) : avg (fun x => sin (r*x)) = 0 := by
  unfold avg
  by_cases h : r = 0
  · simp [h]
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast h
  rw [intervalIntegral.integral_comp_mul_left sin hr,integral_sin,mul_zero,
    cos_zero,Real.cos_int_mul_two_pi]
  simp

theorem avg_split (f g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x, 2*f x=g x+h x) :
    2*avg f=avg g+avg h := by
  have hur : (fun x => 2*f x) = (fun x => g x+h x) := funext he
  unfold avg
  rw [← mul_div_assoc,← intervalIntegral.integral_const_mul,hur,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    add_div]

theorem avg_neg (f : ℝ → ℝ) : avg (fun x => -f x) = -avg f := by
  rw [avg,intervalIntegral.integral_neg,avg,neg_div]

theorem rotor {k l : ℤ} (hk : 0 < k) (hl : 0 < l) :
    let d : ℝ := if k = l then 1 else 0
    2*avg (fun x => cos (k*x)*cos (l*x)) = d ∧
    2*avg (fun x => sin (k*x)*sin (l*x)) = d ∧
    2*avg (fun x => sin (k*x)*cos (l*x)) = 0 := by
  intro d
  have hkl : k+l ≠ 0 := by omega
  have ha : avg (fun x => cos (((k-l:ℤ):ℝ)*x)) = d := by
    simp only [avg_cos,sub_eq_zero,d]
  have hb : avg (fun x => cos (((k+l:ℤ):ℝ)*x)) = 0 := by rw [avg_cos,if_neg hkl]
  refine ⟨?_,?_,?_⟩
  · rw [avg_split _ (fun x => cos (((k-l:ℤ):ℝ)*x))
      (fun x => cos (((k+l:ℤ):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,
      ha,hb,add_zero]
    intro x
    push_cast
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  · rw [avg_split _ (fun x => cos (((k-l:ℤ):ℝ)*x))
      (fun x => -cos (((k+l:ℤ):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,
      ha,avg_neg,hb,neg_zero,add_zero]
    intro x
    push_cast
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  · rw [avg_split _ (fun x => sin (((k-l:ℤ):ℝ)*x))
      (fun x => sin (((k+l:ℤ):ℝ)*x)) (by fun_prop) (by fun_prop) ?_,
      avg_sin,avg_sin,add_zero]
    intro x
    push_cast
    rw [sub_mul,add_mul,Real.sin_sub,Real.sin_add]
    ring

end ModularTime.Gowdy.Arc
