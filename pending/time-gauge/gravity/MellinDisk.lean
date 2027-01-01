import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Closed contours inside an open disk give a uniform estimate for
the Euler derivative on every smaller disk. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin

open Filter Set Metric
open scoped NNReal Topology Polynomial
set_option maxHeartbeats 500000


def OnDisks (c : ℂ) (R : ℝ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) :=
  ∀ r : ℝ, 0 < r → r < R → TendstoUniformlyOn F f atTop (ball c r)

def euler (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

theorem OnDisks.euler_limit {c : ℂ} {R : ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : OnDisks c R F f) (hF : ∀ n, Differentiable ℂ (F n))
    (hf : DifferentiableOn ℂ f (ball c R)) :
    OnDisks c R (fun n => euler (F n)) (euler f) := by
  intro r hr hR
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let d := (R-r)/2
  let B := r+‖c‖+1
  have hd : 0 < d := by unfold d; linarith
  have hB : 0 < B := by unfold B; positivity
  have hdR : r+d < R := by unfold d; linarith
  let δ := ε*d/B
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (h (r+d) (by positivity) hdR) δ hδ] with n hn z hz
  have hsub : closedBall z d ⊆ ball c (r+d) := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle w z c]
  have hU : closure (ball z d) ⊆ ball c R :=
    closure_ball_subset_closedBall.trans (hsub.trans (ball_subset_ball hdR.le))
  have hdiff : DiffContOnCl ℂ (f - F n) (ball z d) :=
    ((hf.sub (hF n).differentiableOn).mono hU).diffContOnCl
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C:=δ) hd hdiff
    (fun w hw => by
      rw [Pi.sub_apply,← dist_eq_norm]
      exact (hn w (hsub (mem_closedBall.mpr (mem_sphere.mp hw).le))).le)
  rw [deriv_sub (hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz)))
    (hF n z)] at hderiv
  have hzB : ‖z‖ < B := by
    rw [mem_ball,dist_eq_norm] at hz
    unfold B
    linarith [norm_sub_norm_le z c]
  rw [dist_eq_norm,euler,euler,← mul_sub,norm_mul]
  calc
    _ ≤ ‖z‖ * (δ/d) := mul_le_mul_of_nonneg_left hderiv (norm_nonneg _)
    _ < B * (δ/d) := mul_lt_mul_of_pos_right hzB (by positivity)
    _ = ε := by unfold δ; field_simp

#print axioms OnDisks.euler_limit
end ADM.Quantum.Response.Mellin
