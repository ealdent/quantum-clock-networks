import VolumeBorn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth truncations of data preserve each finite domain of dependence -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology Interval
set_option maxHeartbeats 800000

variable {a b : ℝ} {g f : ℝ → ℂ}

theorem local_series (P : Field) {D D' : Field}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, D (x,y) = D' (x,y))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    series P D (x,y) = series P D' (x,y) := by
  have e (n : ℕ) : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, term P D n (u,w) = term P D' n (u,w) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro u hu w hw
      rw [term,term]
      exact congrArg Neg.neg (triangle_congr (F := P * term P D n) (G := P * term P D' n)
        (fun k hk l hl => congrArg (P (k,l)*·) (ih k hk l hl)) hu hw)
  exact tsum_congr fun n => e n x hx y hy

theorem evolve_agree (v : ℝ) (U : ℝ × ℝ → ℝ) (κ t x : ℝ)
    (h : EqOn f g (Icc (x-|v*t|) (x+|v*t|))) :
    evolve v U κ f (t,x) = evolve v U κ g (t,x) := by
  apply local_series _ _ (null_mem v t x).1 (null_mem v t x).2
  intro u hu w hw
  have e : (∫ r in w..u, initialVelocity κ f r) = ∫ r in w..u, initialVelocity κ g r :=
    intervalIntegral.integral_congr (fun r hr =>
      congrArg ((Complex.I * (κ:ℂ) - 1/2)*·) (h (uIcc_subset_Icc hw hu hr)))
  rw [data,data,e,h hu,h hw]

def trim (n : ℕ) (g : ℝ → ℂ) (x : ℝ) :=
  (Real.smoothTransition ((n:ℝ)+1-x^2):ℂ) * g x

theorem trim_c2 (n : ℕ) (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (trim n g) := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact (Complex.ofRealCLM.contDiff.comp
    (h.comp (f := fun x : ℝ => (n:ℝ)+1-x^2) (by fun_prop))).mul hg

theorem trim_compact (n : ℕ) (g : ℝ → ℂ) : HasCompactSupport (trim n g) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((n:ℝ)+1)) (b := (n:ℝ)+1))
  intro x hx
  by_contra he
  have h : (n:ℝ)+1-x^2 ≤ 0 := by
    have ht : (n:ℝ)+1 < |x| := lt_of_not_ge fun h => he (abs_le.mp h)
    nlinarith [sq_abs x, show (0:ℝ) ≤ n by positivity]
  exact hx (by rw [trim,Real.smoothTransition.zero_of_nonpos h,Complex.ofReal_zero,zero_mul])

theorem trim_exact {n : ℕ} {x : ℝ} (g : ℝ → ℂ) (h : x^2 ≤ n) : trim n g x = g x := by
  rw [trim,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (n:ℝ)+1-x^2),
    Complex.ofReal_one,one_mul]

theorem trim_error (n : ℕ) (g : ℝ → ℂ) (x : ℝ) : ‖trim n g x - g x‖ ≤ ‖g x‖ := by
  rw [trim,← sub_one_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h := Real.smoothTransition.le_one ((n:ℝ)+1-x^2)
  have l := Real.smoothTransition.nonneg ((n:ℝ)+1-x^2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem evolve_trim (v : ℝ) (U : ℝ × ℝ → ℝ) (κ : ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    ∀ᶠ n : ℕ in atTop, evolve v U κ (trim n g) (t,x) = evolve v U κ g (t,x) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((|x|+|v*t|)^2))] with n hn
  apply evolve_agree
  intro r hr
  have h : |r| ≤ |x|+|v*t| := abs_le.mpr
    ⟨by linarith [hr.1,neg_le_abs x],by linarith [hr.2,le_abs_self x]⟩
  apply trim_exact
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans hn

#print axioms local_series
#print axioms evolve_agree
#print axioms trim_c2
#print axioms trim_compact
#print axioms trim_error
#print axioms evolve_trim
end ADM.Cone.KG.Observe
