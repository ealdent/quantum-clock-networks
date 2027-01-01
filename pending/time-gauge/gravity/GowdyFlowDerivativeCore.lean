import GowdyFlowDerivativePolar
import Mathlib.Algebra.Field.Periodic

/-! # Spatial differentiation commutes with Cauchy evolution

The final probe has zero position and momentum equal to the derivative
discrepancy. It only needs one continuous derivative. The momentum
identity then follows from equality of mixed partials on positive times.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy.Data
open Set Real Filter Back
open scoped ContDiff Topology ENat
set_option maxHeartbeats 790000

variable {s t : ℝ} {d e d' : Data}

private theorem zero_of_square {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (h : (∫ x in 0..2*π, f x ^ 2) = 0) (x : ℝ) :
    f x = 0 := by
  have hπ : 0 < 2*π := by positivity
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hπ x
  rw [hxy]
  by_contra hn
  have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) hπ continuousOn_const (hf.pow 2).continuousOn
    (fun z _ => sq_nonneg (f z)) ⟨y, ⟨hy.1,hy.2.le⟩, sq_pos_of_ne_zero hn⟩
  simp [h] at he

theorem deriv_g_of_pairing (hd : d.Circle) (hd' : d'.Circle)
    (h : ∀ e : Data, e.Circle → omega d' e = polar d e) : deriv d.g = d'.g := by
  let f := deriv d.g - d'.g
  have h₁ : ContDiff ℝ 1 (deriv d.g) := d.g2.deriv'
  have hf : ContDiff ℝ 1 f := h₁.sub (d'.g2.of_le (by norm_num))
  have hp : Function.Periodic f (2*π) := (periodic_deriv hd.1).sub hd'.1
  let e : Data := ⟨fun _ => 0, f, contDiff_const, hf⟩
  have he := h e ⟨fun _ => rfl, hp⟩
  have hj : (∫ x in 0..2*π, f x ^ 2) = polar d e - omega d' e := by
    simp only [polar, omega, e, deriv_const', mul_zero, zero_add, sub_zero]
    rw [← intervalIntegral.integral_sub
      ((h₁.continuous.mul hf.continuous).intervalIntegrable _ _)
      ((d'.g2.continuous.mul hf.continuous).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, Pi.sub_apply]
    ring
  rw [he, sub_self] at hj
  exact funext fun x => sub_eq_zero.mp (zero_of_square hf.continuous hp hj x)

theorem flow_deriv_g (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p)
    (hs : 0 < s) (ht : 0 < t) : deriv (d.flow hs ht).g = (d'.flow hs ht).g :=
  deriv_g_of_pairing (flow_circle hd hs ht) (flow_circle (circle_deriv hd hg hp) hs ht)
    (fun _ he => flow_omega_deriv hd hg hp hs ht he)

theorem dx_solution_eq (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p)
    (hs : 0 < s) (q : ℝ × ℝ) (hq : 0 < q.1) : dx (d.solution s) q = d'.solution s q :=
  congrFun (flow_deriv_g hd hg hp hs hq) q.2

theorem flow_deriv_p (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p)
    (hs : 0 < s) (ht : 0 < t) : deriv (d.flow hs ht).p = (d'.flow hs ht).p := by
  funext x
  change deriv (fun y => t * dt (d.solution s) (t,y)) x = t * dt (d'.solution s) (t,x)
  rw [deriv_const_mul_field]
  change t * dx (dt (d.solution s)) (t,x) = _
  rw [← (d.solution_c2 hs).regular.mixed (t,x) ht, dt_congr (dx_solution_eq hd hg hp hs) (t,x) ht]

theorem flow_deriv (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p)
    (hs : 0 < s) (ht : 0 < t) :
    deriv (d.flow hs ht).g = (d'.flow hs ht).g ∧ deriv (d.flow hs ht).p = (d'.flow hs ht).p :=
  ⟨flow_deriv_g hd hg hp hs ht, flow_deriv_p hd hg hp hs ht⟩

#print axioms deriv_g_of_pairing
#print axioms flow_deriv_g
#print axioms dx_solution_eq
#print axioms flow_deriv_p
#print axioms flow_deriv

end ADM.Gowdy.Cauchy.Data
