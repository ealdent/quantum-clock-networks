import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The large-radius material contact and an unbounded proper-length record.
   No spacetime-time coordinate is selected. -/
noncomputable section
open Real MeasureTheory Set
namespace Exterior

def load (u : ℝ) := 100*(1-1600*u^2)/(1+1600*u^2)

theorem contact (u : ℝ) (hu : 0 ≤ u) :
    -100 ≤ load u ∧ load u ≤ 100 ∧
    (0.027 ≤ u → load u ≤ -5) ∧ (u ≤ 0.0235 → 5 ≤ load u) := by
  have hp : 0 < 1+1600*u^2 := by positivity
  unfold load
  simp only [le_div_iff₀ hp,div_le_iff₀ hp]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  all_goals intro h; nlinarith

theorem saturated (r : ℝ) (hr : 43 ≤ r) : 5 ≤ load (1/r) := by
  have rp : 0 < r := by linarith
  apply (contact _ (by positivity)).2.2.2
  rw [div_le_iff₀ rp]
  linarith

theorem strain (u : ℝ) :
    0 ≤ 640000*u^2/(1+1600*u^2)^2 ∧ 640000*u^2/(1+1600*u^2)^2 ≤ 100 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1600*u^2-1)]

def A (j : ℝ) := 0.144^2/(4*j^2)-1
def speedSq (j r : ℝ) := A j * r^2 + 0.088 + j^2/(4*r^2)
def element (j r : ℝ) := 1/√(speedSq j r)

theorem rateBounds (j : ℝ) (lo : 0.00059 ≤ j) (hi : j ≤ 0.063) :
    0 < A j ∧ A j ≤ 16000 := by
  have pj : 0 < j := by linarith
  unfold A
  rw [sub_pos,lt_div_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem exteriorNormal (j u : ℝ) (lo : 0 ≤ j) (hi : j ≤ 0.063)
    (hu : 0 ≤ u) (ku : u ≤ 2.8) : j^2*u^2 < 0.144 := by
  have z := mul_le_mul (pow_le_pow_left₀ lo hi 2) (pow_le_pow_left₀ hu ku 2)
    (sq_nonneg _) (by positivity)
  linarith

theorem speeds (j r : ℝ) (lo : 0.00059 ≤ j) (hi : j ≤ 0.063) (hr : 43 ≤ r) :
    0 < speedSq j r ∧ speedSq j r ≤ (130*r)^2 := by
  have rp : 0 < r := by linarith
  obtain ⟨h1,h2⟩ := rateBounds j lo hi
  have e : j^2/(4*r^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold speedSq
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]

theorem lower (j r : ℝ) (lo : 0.00059 ≤ j) (hi : j ≤ 0.063) (hr : 43 ≤ r) :
    r⁻¹/130 ≤ element j r := by
  have rp : 0 < r := by linarith
  obtain ⟨p,q⟩ := speeds j r lo hi hr
  have g := (sqrt_le_left (by positivity : 0 ≤ 130*r)).mpr q
  have k : 0 < √(speedSq j r) := sqrt_pos.mpr p
  unfold element
  field_simp
  linarith

theorem length (j R : ℝ) (lo : 0.00059 ≤ j) (hi : j ≤ 0.063) (hR : 43 ≤ R) :
    log R / 130 - log 43 / 130 ≤ (∫ r in (43:ℝ)..R, element j r) := by
  have base (r : ℝ) (hr : r ∈ uIcc 43 R) : 43 ≤ r := by
    rw [uIcc_of_le hR] at hr
    exact hr.1
  have rp (r : ℝ) (hr : r ∈ uIcc 43 R) : 0 < r := by linarith [base r hr]
  have h : ContinuousOn (fun r : ℝ => r⁻¹/130) (uIcc 43 R) := by
    exact (continuousOn_id.inv₀ (fun r hr => (rp r hr).ne')).div_const _
  have hc : ContinuousOn (element j) (uIcc 43 R) := by
    apply ContinuousOn.div continuousOn_const _
      (fun r hr => (sqrt_pos.mpr (speeds _ _ lo hi (base r hr)).1).ne')
    unfold speedSq
    apply ContinuousOn.sqrt
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.div continuousOn_const
      (by fun_prop) ?_)
    intro r hr
    have := rp r hr
    positivity
  have hs := intervalIntegral.integral_mono_on (μ:=volume) hR h.intervalIntegrable
    hc.intervalIntegrable (fun r hr => lower j r lo hi hr.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => log r / 130)
    (fun r hr => (hasDerivAt_log (rp r hr).ne').div_const 130) h.intervalIntegrable] at hs
  exact hs

theorem unbounded (j B : ℝ) (lo : 0.00059 ≤ j) (hi : j ≤ 0.063) :
    ∃ R : ℝ, 43 ≤ R ∧ B < ∫ r in (43:ℝ)..R, element j r := by
  let a := log 43 + 130*(|B|+1)
  have h : 43 ≤ exp a := by
    rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 43) (exp_pos a), log_exp]
    unfold a
    linarith [abs_nonneg B]
  refine ⟨exp a,h,lt_of_lt_of_le ?_ (length j _ lo hi h)⟩
  rw [log_exp]
  unfold a
  linarith [le_abs_self B]

#print axioms contact
#print axioms saturated
#print axioms strain
#print axioms rateBounds
#print axioms exteriorNormal
#print axioms speeds
#print axioms lower
#print axioms length
#print axioms unbounded
end Exterior
