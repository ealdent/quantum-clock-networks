import ModularTime.Double

/-! Cosine averaging of a squared norm. The real derivatives are obtained
by differentiating the finite Fourier expansion term by term. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
open scoped ComplexConjugate
noncomputable section
variable {I J T : Type} [Fintype J] [Fintype T] {A : Dates T}
  {x : I → ℝ} {u : I → J → ℂ}

def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
def wave (z : ℂ) (x t : ℝ) := (z * phase (x*t)).re
def freq (x : ℝ) := (x:ℂ)*Complex.I

theorem wave_der (z : ℂ) (x t : ℝ) :
    HasDerivAt (wave z x) (wave (z * freq x) x t) t := by
  let a := freq x
  have e (s : ℝ) : phase (x*s) = Complex.exp (a*(s:ℂ)) := by
    unfold phase a freq
    rw [Complex.ofReal_mul,mul_right_comm]
  have d := HasDerivAt.real_of_complex (z := t)
    (((hasDerivAt_id' (t:ℂ)).const_mul a).cexp.const_mul z)
  unfold wave
  simp_rw [e]
  simpa only [a,mul_one,← mul_assoc,mul_right_comm _ (Complex.exp _) (freq x)] using d

theorem wave_average (z : ℂ) (x a t : ℝ) :
    sym (wave z x) a t = wave z x t * cos (x*a) := by
  have h : phase (x*(t+a)) = phase (x*t) * phase (x*a) := by
    simp only [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  have j : phase (x*(t-a)) = phase (x*t) * conj (phase (x*a)) := by
    rw [show x*(t-a) = x*t + -(x*a) by ring]
    simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]
  simp only [sym,wave,h,j,← mul_assoc,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  have r : (phase (x*a)).re = cos (x*a) := Complex.exp_ofReal_mul_I_re _
  rw [r]
  ring

def twist (x : I → ℝ) (c : I → ℂ) (t : ℝ) (i : I) := c i * phase (x i*t)
def coeff (u : I → J → ℂ) (c : I → ℂ) (i j : I) :=
  conj (c i) * c j * dot (u i) (u j)
def response (s : Finset I) (u : I → J → ℂ) (x : I → ℝ) (c : I → ℂ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, wave (coeff u c i j * freq (x j-x i)^n) (x j-x i) t

theorem response_der (s : Finset I) (u : I → J → ℂ) (x : I → ℝ) (c : I → ℂ)
    (n : ℕ) (t : ℝ) : HasDerivAt (response s u x c n) (response s u x c (n+1) t) t := by
  unfold response
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  rw [pow_succ,← mul_assoc]
  exact wave_der _ _ _

theorem twist_coeff (u : I → J → ℂ) (x : I → ℝ) (c : I → ℂ) (i j : I) (t : ℝ) :
    coeff u c i j * phase ((x j-x i)*t) =
    conj (twist x c t i) * twist x c t j * dot (u i) (u j) := by
  have h : phase ((x j-x i)*t) = conj (phase (x i*t))*phase (x j*t) := by
    simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  rw [h,coeff,twist,twist,map_mul]
  ring

theorem response_zero (s : Finset I) (u : I → J → ℂ) (x : I → ℝ) (c : I → ℂ) (t : ℝ) :
    response s u x c 0 t = size (combine s u (twist x c t)) := by
  have h := dot_self (combine s u (twist x c t))
  rw [dot_sum] at h
  simpa only [response,wave,pow_zero,mul_one,twist_coeff,Complex.re_sum,
    Complex.ofReal_re] using congrArg Complex.re h

theorem Coupled.sym_mean (h : Coupled A x u) (s : Finset I) (c : I → ℂ) :
    average A (response s u x c 0) (sq s c) := by
  classical
  intro t
  have pair (i j : I) :
      ∑ k, A.w k * sym (wave (coeff u c i j) (x j-x i)) (A.y k) t =
        if i = j then ‖c i‖^2 else 0 := by
    simp_rw [wave_average,mul_left_comm (A.w _) (wave _ _ _),← mul_sum]
    split
    · subst j
      simp [wave,coeff,dot_self,h.unit,phase,cnorm,A.total,-Complex.ofReal_pow]
    · next ne =>
      by_cases e : dot (u i) (u j) = 0
      · simp [wave,coeff,e]
      · have z : A.zero (x j-x i) := by
          rw [← A.even,abs_sub_comm]
          exact (A.even _).mpr (h.zeros i j ne e).2
        rw [show (∑ k, A.w k*cos ((x j-x i)*A.y k)) = 0 from z,mul_zero]
  have expn (k : T) : sym (response s u x c 0) (A.y k) t =
      ∑ i ∈ s, ∑ j ∈ s, sym (wave (coeff u c i j) (x j-x i)) (A.y k) t := by
    simp only [response,sym, pow_zero,mul_one,← sum_add_distrib,sum_div]
  simp only [expn,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp [pair,hi]

end
end ModularTime.Mixed
