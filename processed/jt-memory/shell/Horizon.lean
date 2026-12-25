import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Actual inverse-radius integrals and adjacent-level phase differences,
   for the reduced scattering quantization in README.md. -/
noncomputable section
open Real Set MeasureTheory
namespace Horizon
def L : ℝ := 0.0009995
def H : ℝ := 0.0010005
def A (m j : ℝ) := (0.16-0.016)^2/(4*(j+m)^2)-1
def W (m j u : ℝ) := A m j + (0.16+0.016)/2*u^2 + (j+m)^2/4*u^4
def rate (m j u : ℝ) := 1 / √(W m j u)
def integral (m j : ℝ) := ∫ u in (0.025:ℝ)..2.5, rate m j u
def angle (m : ℝ) := (∫ j in L..H, integral m j) / (H-L)

theorem average (f : ℝ → ℝ) (a b x y : ℝ) (h : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (bounds : ∀ t ∈ Icc a b, x ≤ f t ∧ f t ≤ y) :
    (b-a)*x ≤ (∫ t in a..b, f t) ∧ (∫ t in a..b, f t) ≤ (b-a)*y := by
  have lo := intervalIntegral.integral_mono_on h
    (intervalIntegrable_const (c:=x)) hf (fun t ht => (bounds t ht).1)
  have hi := intervalIntegral.integral_mono_on h hf
    (intervalIntegrable_const (c:=y)) (fun t ht => (bounds t ht).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro lo hi

theorem flat (j : ℝ) (hj : j ∈ Icc L H) :
    5100 ≤ A 0 j ∧ 0.45 ≤ A 0.0586 j ∧ A 0.0586 j ≤ 0.47 := by
  rcases hj with ⟨h,k⟩
  unfold L at h
  unfold H at k
  have jp : 0 < j := by linarith
  have jl : 0.0009995^2 ≤ j^2 := by nlinarith
  have jh : j^2 ≤ 0.0010005^2 := by nlinarith
  have j1 : 0.0595995^2 ≤ (j+0.0586)^2 := by nlinarith
  have j2 : (j+0.0586)^2 ≤ 0.0596005^2 := by nlinarith
  unfold A
  simp only [add_zero]
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity),le_sub_iff_add_le,
      le_div_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem radialBounds (j u : ℝ) (hj : j ∈ Icc L H) (hu : u ∈ Icc (0:ℝ) 2.5) :
    5100 ≤ W 0 j u ∧
    0.45+0.088*u^2 ≤ W 0.0586 j u ∧ W 0.0586 j u ≤ 0.47+0.094*u^2 := by
  obtain ⟨h,f,g⟩ := flat j hj
  have hp : 0 ≤ j^2/4*u^4 := by positivity
  have z : (j+0.0586)^2 ≤ 0.06^2 := by
    rcases hj with ⟨hj,k⟩
    unfold H at k
    unfold L at hj
    nlinarith
  have v : u^2 ≤ 2.5^2 := pow_le_pow_left₀ hu.1 hu.2 2
  have h' := mul_le_mul z (show u^4 ≤ 2.5^2*u^2 from by
    nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg u)]) (by positivity) (by positivity)
  have hz : 0 ≤ (j+0.0586)^2/4*u^4 := by positivity
  unfold W
  simp only [add_zero]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem intRate (m j a b : ℝ) (hA : 0 < A m j) :
    IntervalIntegrable (rate m j) volume a b := by
  have hp (x : ℝ) : 0 < W m j x := by unfold W; positivity
  have hc : Continuous (rate m j) := by
    apply Continuous.div continuous_const _ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
    unfold W
    fun_prop
  exact hc.intervalIntegrable _ _

theorem invBounds (w l h : ℝ) (hl : 0 < l) (hh : 0 < h)
    (a : (1/h)^2 ≤ w) (b : w ≤ (1/l)^2) :
    l ≤ 1/√w ∧ 1/√w ≤ h := by
  have hp : 0 < √w := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) a)
  rw [le_div_iff₀ hp, mul_comm l, ← le_div_iff₀ hl, div_le_iff₀ hp,
    mul_comm h, ← div_le_iff₀ hh]
  exact ⟨(Real.sqrt_le_left (by positivity)).mpr b, Real.le_sqrt_of_sq_le a⟩

theorem atJ (j : ℝ) (hj : j ∈ Icc L H) :
    (0 ≤ integral 0 j ∧ integral 0 j ≤ 0.04) ∧
    (2.76 ≤ integral 0.0586 j ∧ integral 0.0586 j ≤ 3.48) := by
  obtain ⟨ha,hb,_⟩ := flat j hj
  have int := intRate 0.0586 j 0.025 1.25 (by linarith)
  have it := intRate 0.0586 j 1.25 2.5 (by linarith)
  have i0 := intRate 0 j 0.025 2.5 (by linarith)
  unfold integral
  constructor
  · have h := average _ _ _ 0 0.015 (by norm_num) i0 (by
      intro u hu
      have g := (radialBounds j u hj ⟨by linarith [hu.1],hu.2⟩).1
      have f : 70 ≤ √(W 0 j u) := Real.le_sqrt_of_sq_le (by linarith)
      unfold rate
      exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩)
    constructor <;> linarith
  · have h := average _ _ _ 1.27 1.50 (by norm_num) int (by
      intro u hu
      have g := (radialBounds j u hj ⟨by linarith [hu.1],by linarith [hu.2]⟩).2
      apply invBounds _ _ _ (by norm_num) (by norm_num)
      · nlinarith [g.1]
      · nlinarith [g.2,hu.1,hu.2])
    have k := average _ _ _ 0.97 1.31 (by norm_num) it (by
      intro u hu
      have g := (radialBounds j u hj ⟨by linarith [hu.1],hu.2⟩).2
      apply invBounds _ _ _ (by norm_num) (by norm_num)
      · nlinarith [g.1,hu.1]
      · nlinarith [g.2,hu.1,hu.2])
    rw [← intervalIntegral.integral_add_adjacent_intervals int it]
    constructor <;> linarith

/-- The max extension only proves continuity outside the physical rectangle.
    The observable itself always uses the unmodified radial integral. -/
theorem intAngle (m : ℝ) (hm : m = 0 ∨ m = 0.0586) :
    IntervalIntegrable (integral m) volume L H := by
  let ext := fun j u => 1 / √(max 0.45 (W m (max L j) u))
  have hl : 0 < L := by norm_num [L]
  have he : Continuous (Function.uncurry ext) := by
    change Continuous (fun p : ℝ × ℝ => 1 / √(max 0.45 (W m (max L p.1) p.2)))
    apply Continuous.div continuous_const _ (fun x => (Real.sqrt_pos.mpr
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.45) (le_max_left _ _))).ne')
    have hmp : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
    have hk (p : ℝ × ℝ) : 4 * (max L p.1 + m)^2 ≠ 0 := by
      have hp := lt_of_lt_of_le hl (le_max_left L p.1)
      positivity
    unfold W A
    fun_prop (disch := exact hk)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=ext) he 0.025 2.5 (μ:=volume)
  apply ContinuousOn.intervalIntegrable
  apply hc.continuousOn.congr
  intro j hj
  rw [uIcc_of_le (by norm_num [L,H] : L ≤ H)] at hj
  unfold integral
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by norm_num : (0.025:ℝ) ≤ 2.5)] at hu
  have g := radialBounds j u hj ⟨by linarith [hu.1],hu.2⟩
  have ge : 0.45 ≤ W m j u := by
    rcases hm with rfl | rfl
    · linarith [g.1]
    · nlinarith [g.2.1]
  dsimp [ext,rate]
  rw [max_eq_right hj.1, max_eq_right ge]

theorem horizon :
    0.644 ≤ 1/2 + (3/40)*(cos (angle 0) - cos (angle 0.0586)) := by
  have p : L < H := by norm_num [L,H]
  have i := average _ _ _ 0 0.04 p.le (intAngle 0 (.inl rfl))
    (fun j hj => (atJ j hj).1)
  have k := average _ _ _ 2.76 3.48 p.le (intAngle 0.0586 (.inr rfl))
    (fun j hj => (atJ j hj).2)
  have h := sub_pos.mpr p
  have a : |angle 0| ≤ 0.04 := by
    unfold angle
    rw [abs_le, le_div_iff₀ h, div_le_iff₀ h]
    constructor <;> linarith
  have b : |angle 0.0586 - π| ≤ 0.39 := by
    unfold angle
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ h, sub_le_iff_le_add, div_le_iff₀ h]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right pi_lt_d2.le h.le]
    · nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le h.le]
  have e := Real.one_sub_sq_div_two_le_cos (x:=angle 0.0586 - π)
  rw [cos_sub_pi] at e
  have aa := sq_le_sq.mpr (a.trans (le_abs_self _))
  have bb := sq_le_sq.mpr (b.trans (le_abs_self _))
  linarith [Real.one_sub_sq_div_two_le_cos (x:=angle 0)]

theorem localDisplay :
    0.591 ≤ 1/2 + (2/π)*(3/40)*(cos (angle 0) - cos (angle 0.0586)) := by
  have c : (3/40)*(cos (angle 0) - cos (angle 0.0586)) ≥ 0.144 := by
    linarith [horizon]
  have k : 0.633 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  rw [mul_assoc]
  linarith only [mul_le_mul k c (by norm_num) (by positivity)]

#print axioms localDisplay
#print axioms average
#print axioms flat
#print axioms radialBounds
#print axioms intRate
#print axioms invBounds
#print axioms atJ
#print axioms intAngle
#print axioms horizon
end Horizon
