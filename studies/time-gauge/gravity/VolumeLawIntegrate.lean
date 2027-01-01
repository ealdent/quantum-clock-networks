import VolumeLawGauge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Exact torus change of variables for the first-circle diffeomorphisms -/
noncomputable section
namespace ADM.VolumeLaw
open Real Set TorusSpace MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1080000

def jacField {u : ℝ} (hu : |u| < 1) (a : ℝ) : R :=
  ⟨fun p => jac u a (p 0),(jac_smooth hu a).comp (contDiff_apply ℝ ℝ 0),by
    intro i p
    by_cases hi : i = 0
    · simp only [Pi.add_apply,Pi.smul_apply,axis,hi,if_true,smul_eq_mul,mul_one,
        jac,add_sub_right_comm,cos_add_two_pi]
    · simp [axis,hi]⟩

theorem jacField_eval {u : ℝ} (hu : |u| < 1) (a : ℝ) (p : Point) :
    eval p (jacField hu a) = jac u a (p 0) := rfl

theorem jacField_pos {u : ℝ} (hu : |u| < 1) (a : ℝ) (p : Point) :
    0 < eval p (jacField hu a) := jac_pos hu a _

theorem jac_inverse {u : ℝ} (hu : |u| < 1) (a x : ℝ) :
    jac (-u) a (angle u a x) * jac u a x = 1 := by
  have h := (angle_deriv (neg_valid hu) a (angle u a x)).comp x (angle_deriv hu a x)
  have k : angle (-u) a ∘ angle u a = id := funext fun t => angle_inverse hu a t
  rw [k] at h
  exact h.unique (hasDerivAt_id x)

theorem jacField_inverse {u : ℝ} (hu : |u| < 1) (a : ℝ) :
    pull hu a (jacField (neg_valid hu) a) * jacField hu a = 1 := by
  apply eval_ext
  intro x
  rw [map_mul,pull_eval,jacField_eval,jacField_eval,map_one,move_first]
  exact jac_inverse hu a _

def marginal (f : R) (t : ℝ) :=
  ∫ b in (0:ℝ)..2*π, ∫ c in (0:ℝ)..2*π, eval ![t,b,c] f

theorem avg_marginal (f : R) :
    avg f = (∫ t in (0:ℝ)..2*π, marginal f t) / (2*π)^3 := avg_apply _

theorem marginal_continuous (f : R) : Continuous (marginal f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun t b => ∫ c in (0:ℝ)..2*π, eval ![t,b,c] f)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun p : ℝ × ℝ => fun c => eval ![p.1,p.2,c] f)
  exact (smooth f).continuous.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
    (![p.1.1,p.1.2,p.2] : Point)) by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop)

theorem marginal_period (f : R) : Function.Periodic (marginal f) (2*π) := by
  intro t
  have e (b c : ℝ) : (![t+2*π,b,c] : Point) = ![t,b,c] + (2*π) • axis 0 := by
    ext i
    fin_cases i <;> simp [axis]
  simp only [marginal,e,periodic f 0 _]

theorem marginal_axis (f g : R) (r : ℝ → ℝ) (h : ∀ p, eval p f = r (p 0)) (t : ℝ) :
    marginal (f*g) t = r t * marginal g t := by
  simp only [marginal,map_mul,h,Matrix.cons_val_zero,intervalIntegral.integral_const_mul]

theorem marginal_transform {u : ℝ} (hu : |u| < 1) (a : ℝ) (f : R) (t : ℝ) :
    marginal (pull hu a f * jacField hu a) t = marginal f (angle u a t) * jac u a t := by
  have e (b c : ℝ) : move u a ![t,b,c] = ![angle u a t,b,c] := by
    ext i
    fin_cases i <;> simp [move]
  simp only [marginal,map_mul,pull_eval,jacField_eval,e,Matrix.cons_val_zero,
    intervalIntegral.integral_mul_const]

theorem periodic_integral {g : ℝ → ℝ} (hc : Continuous g)
    (hp : Function.Periodic g (2*π)) (t : ℝ) :
    (∫ s in t..t+2*π, g s) = ∫ s in (0:ℝ)..2*π, g s := by
  have ht := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) g (2*π)
  simp only [hp _,zero_add] at ht
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t+2*π))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 (2*π)) (hc.intervalIntegrable (2*π) (t+2*π))
  linear_combination h₁ - h₂ - ht

theorem avg_transform {u : ℝ} (hu : |u| < 1) (a : ℝ) (f : R) :
    avg (pull hu a f * jacField hu a) = avg f := by
  rw [avg_marginal,avg_marginal]
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=2*π)
    (fun x _ => angle_deriv hu a x) (jac_smooth hu a).continuous.continuousOn
    (marginal_continuous f)
  simp only [Function.comp_apply] at h
  have ht : angle u a (2*π) = angle u a 0 + 2*π := by
    simpa only [zero_add] using angle_period u a 0
  simp_rw [marginal_transform]
  rw [h,ht,periodic_integral (marginal_continuous f) (marginal_period f)]

#print axioms jacField_inverse
#print axioms marginal_continuous
#print axioms avg_transform
end ADM.VolumeLaw
