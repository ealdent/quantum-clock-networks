import ClockFlow.Damped
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Compute the moments from the resolvent equation tested against a
wave. The auxiliary g is λ times the smoothed wave plus its derivative. -/
noncomputable section
namespace ClockFlow.Support
open Real MeasureTheory
variable {s A B : ℝ} {f g v : ℝ → ℝ}

def sample (s : ℝ) (n : ℕ) := n+s+2

theorem smoothed (β : ℝ) (h : ∀ t, HasDerivAt v (g t) t)
    (q : ∀ t, HasDerivAt g (β^2*v t-f t) t) (t : ℝ) :
    HasDerivAt (fun x => β*v x+g x) (β*(β*v t+g t)-f t) t := by
  convert ((h t).const_mul β).add (q t) using 1
  ring

def boundary (s : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) := x^(n+1)*density s g x

theorem boundary_deriv (n : ℕ)
    (q : ∀ t, HasDerivAt g (sample s n*g t-f t) t) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundary s n g) (x^n*density s f x) x := by
  have l := hasDerivAt_log hx.ne'
  have v := ((hasDerivAt_id' x).fun_mul (l.const_mul s).exp).fun_mul
    ((q (-log x)).comp x l.neg)
  convert ((hasDerivAt_id' x).fun_pow (n+1)).fun_mul v using 1
  simp only [density,Function.comp_apply,Pi.neg_apply,sample,Nat.cast_add,Nat.cast_one,
    Nat.add_succ_sub_one, pow_succ]
  field_simp
  ring

theorem static_moment (n : ℕ) (hf : Continuous f) (p : 0 < A)
    (growth : ∀ x, 0 ≤ x → |f x| ≤ A*exp (s*x))
    (q : ∀ t, HasDerivAt g (sample s n*g t-f t) t) (b : 0 < B)
    (slow : ∀ x, 0 ≤ x → |g x| ≤ B*exp (s*x)) :
    (∫ x in (0:ℝ)..1, x^n*density s f x) = g 0 := by
  have cf := regular hf p growth
  have cg := regular (continuous_iff_continuousAt.mpr (fun x => (q x).continuousAt)) b slow
  have e : Continuous (boundary s n g) := (continuous_id.pow _).mul cg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one e.continuousOn
    (fun _ hx => boundary_deriv n q hx.1)
    (((continuous_id.pow _).mul cf).intervalIntegrable 0 1)]
  simp [boundary,density]

theorem static_separation (r : ℕ → ℝ) (hf : Continuous f) (p : 0 < A)
    (growth : ∀ t, 0 ≤ t → |f t| ≤ A*exp (s*t))
    (response : ∀ n : ℕ, ∃ (g : ℝ → ℝ) (B : ℝ), 0 < B ∧ g 0 = r n ∧
      (∀ t, HasDerivAt g (sample s n*g t-f t) t) ∧
      ∀ t, 0 ≤ t → |g t| ≤ B*exp (s*t))
    (decay : ∀ z ∈ Set.Ioo (exp (-1)) 1, ∃ D : ℝ, ∀ n : ℕ, |r n| ≤ D*z^n) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, f x = 0 := by
  apply separation hf p growth
  intro z hz
  obtain ⟨D,k⟩ := decay z hz
  refine ⟨D,fun n => ?_⟩
  obtain ⟨g,B,b,at0,q,t⟩ := response n
  rw [static_moment n hf p growth q b t,at0]
  exact k n

end ClockFlow.Support
