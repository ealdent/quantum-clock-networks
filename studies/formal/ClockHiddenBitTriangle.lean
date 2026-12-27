import Formal.ClockStationarySettings

/-!
Three nonnegative lengths can cancel in the complex plane when
no one side exceeds half the perimeter. Keep the third phase fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

theorem closing {x y z : ℝ} (u : 0 < x) (v : 0 < y) (w : 0 < z)
    (p : x ≤ y+z) (q : y ≤ x+z) (r : z ≤ x+y) :
    ∃ a b : ℂ, Complex.normSq a = 1 ∧ Complex.normSq b = 1 ∧
      (x:ℂ)*a + (y:ℂ)*b + z = 0 := by
  let l := (y^2-x^2-z^2)/(2*z)
  have e : 2*z*l = y^2-x^2-z^2 := mul_div_cancel₀ _ (by positivity)
  have f := mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr r)
  have g := mul_nonneg (sub_nonneg.mpr q) (by positivity : 0 ≤ x+z+y)
  have i : -x ≤ l := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*z)
    linarith only [f,e]
  have j : l ≤ x := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*z)
    linarith only [g,e]
  have h := Real.sq_sqrt (show 0 ≤ x^2-l^2 by
    nlinarith only [mul_nonneg (sub_nonneg.mpr j) (by linarith : 0 ≤ x+l)])
  let m := Real.sqrt (x^2-l^2)
  let a : ℂ := ⟨l,m⟩
  let b : ℂ := ⟨-z-l,-m⟩
  have d : Complex.normSq a = x^2 := by
    change l*l + m*m = x^2
    change m^2 = _ at h
    linarith
  have k : Complex.normSq b = y^2 := by
    change (-z-l)*(-z-l) + (-m)*(-m) = y^2
    change m^2 = _ at h
    linarith only [h,e]
  refine ⟨a/x,b/y,?_,?_,?_⟩
  · rw [map_div₀,d,Complex.normSq_ofReal,← sq,div_self (by positivity)]
  · rw [map_div₀,k,Complex.normSq_ofReal,← sq,div_self (by positivity)]
  rw [mul_div_cancel₀ _ (by exact_mod_cast u.ne'),mul_div_cancel₀ _ (by exact_mod_cast v.ne')]
  apply Complex.ext <;> simp [a,b]

end ClockNetwork.HiddenBit
