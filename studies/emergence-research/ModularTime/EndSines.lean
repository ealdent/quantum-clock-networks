import ModularTime.EndSign
import ModularTime.ChainDense

noncomputable section
namespace ModularTime.Endpoints
open Real MeasureTheory Filter

open Harmonics
open scoped ComplexConjugate

theorem interior_lag {m n : ℕ} (a : 0<m) (b : m<n) :
    0 < sin (m*(π/(n:ℝ))) := by
  have p : (0:ℝ)<m := by positivity
  have h : (m:ℝ)<n := by exact_mod_cast b
  have n0 := p.trans h
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ n0,mul_comm]
  exact mul_lt_mul_of_pos_left h pi_pos

/-- The two nonzero imaginary contributions have the same sign. -/
theorem launch (c d r a u v : ℝ) :
    ((-(a*v:ℝ):ℂ)*((c:ℂ)-Complex.I*r*u)+
       ((d:ℂ)+Complex.I*r*v)*(a*u)).im =
       2*r*a*u*v := by
  simp [Complex.mul_im,Complex.mul_re]
  ring

theorem continue_launch {c d r a u v : ℝ} (hr : r≠0) (ha : a≠0)
    (hu : u≠0) (hv : v≠0) (w : List ℝ) (hw : ∀ x ∈ w, x≠0) :
    ((w.prod:ℂ)*((-(a*v:ℝ):ℂ)*((c:ℂ)-Complex.I*r*u)+
       ((d:ℂ)+Complex.I*r*v)*(a*u))).im ≠ 0 := by
  rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,launch]
  have p := List.prod_ne_zero (l:=w) (fun h => hw 0 h rfl)
  exact mul_ne_zero p (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hr) ha) hu) hv)

/-- All free lags except q₂ may be frozen. A single perturbation repairs
zeros of every remaining sine while preserving the imaginary signal. -/
theorem adjust {F : ℝ → ℝ} {t : ℝ} (hf : Continuous F) (h : F t ≠ 0)
    (l : List ℕ) (hl : ∀ k ∈ l, 0<k) :
    ∃ z : ℝ, F z ≠ 0 ∧ ∀ k ∈ l, sin (k*z) ≠ 0 := by
  have d : Dense {z | ∀ k ∈ l, S k z≠0} := by
    induction l with
    | nil => simp
    | cons k l ih =>
      have a := ih (fun n b => hl n (List.mem_cons_of_mem _ b))
      apply (sine_inter a (hl k List.mem_cons_self)).mono
      rintro z ⟨b,c⟩ i hi
      rcases List.mem_cons.mp hi with rfl|q
      · exact b
      exact c i q
  obtain ⟨z,a,b⟩ := d.inter_open_nonempty _ (isOpen_ne_fun hf (continuous_const (y:=(0:ℝ)))) ⟨t,h⟩
  exact ⟨z,a,b⟩

end ModularTime.Endpoints

