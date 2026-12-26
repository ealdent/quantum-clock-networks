import ClockFlow.Excursion

/-! A two-channel stationary coupling realizing equality in the
deflection inequality. The visible diagonal of the generator is zero. -/
noncomputable section
namespace ClockFlow.Transport.Pulse
open Real
open Complex (I ofReal)
variable {m w : ℝ}

def phase (x : ℝ) := Complex.exp (↑x*I)
def top (w x : ℝ) :=
  phase (-w*x) * ((cos (π*x):ℂ) + (w:ℂ)/(π:ℂ) * (sin (π*x):ℂ) * I)
def hidden (m w x : ℝ) :=
  phase (w*x) * ((m:ℂ)/(π:ℂ) * (sin (π*x):ℂ))
def lower (m w x : ℝ) := (m:ℂ)*phase (2*w*x)
def upper (m w x : ℝ) := -(m:ℂ)*phase (-2*w*x)

theorem unit (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem times (x y : ℝ) : phase x * phase y = phase (x+y) := by
  simp only [phase,← Complex.exp_add,Complex.ofReal_add,add_mul]

theorem start (w : ℝ) : top w 0 = 1 := by simp [top,phase]

theorem stop (w : ℝ) : top w 1 = phase (π-w) := by
  have e : phase π = -1 := Complex.exp_pi_mul_I
  simp only [top,mul_one,cos_pi,sin_pi,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_zero,mul_zero,sub_eq_add_neg,← times,e]
  ring

theorem joins (m w : ℝ) : hidden m w 0 = 0 ∧ hidden m w 1 = 0 := by simp [hidden]

theorem phase_deriv (w x : ℝ) :
    HasDerivAt (fun t => phase (w*t)) (phase (w*x)*(↑w*I)) x := by
  have h : HasDerivAt (fun t => w*t) w x := by simpa using (hasDerivAt_id' x).const_mul w
  exact (h.ofReal_comp.mul_const I).cexp

theorem balance (k : w^2+m^2 = π^2) :
    (w:ℂ)^2+(m:ℂ)^2 = (π:ℂ)^2 := by exact_mod_cast k

theorem top_deriv (k : w^2+m^2 = π^2) (x : ℝ) :
    HasDerivAt (top w) (upper m w x * hidden m w x) x := by
  have h : HasDerivAt (fun t => π*t) π x := by simpa using (hasDerivAt_id' x).const_mul π
  have t := (phase_deriv (-w) x).fun_mul (h.cos.ofReal_comp.add
    ((h.sin.ofReal_comp.const_mul ((w:ℂ)/(π:ℂ))).mul_const I))
  refine t.congr_deriv ?_
  simp only [Pi.add_apply,upper,hidden,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [show -(m:ℂ)*phase (-2*w*x)*(phase (w*x)*((m:ℂ)/↑π * (sin (π*x):ℂ))) =
    -↑m*(phase (-2*w*x)*phase (w*x))*((m:ℂ)/(π:ℂ) * (sin (π*x):ℂ)) by ring,
    times,show -2*w*x+w*x = -w*x by ring]
  have r : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  linear_combination phase (-(w*x)) * (sin (x*π):ℂ) * (balance k)

theorem hidden_deriv (m w x : ℝ) :
    HasDerivAt (hidden m w) (lower m w x * top w x) x := by
  have h : HasDerivAt (fun t => π*t) π x := by simpa using (hasDerivAt_id' x).const_mul π
  have t := (phase_deriv w x).fun_mul (h.sin.ofReal_comp.const_mul ((m:ℂ)/(π:ℂ)))
  refine t.congr_deriv ?_
  simp only [lower,top,Complex.ofReal_mul]
  rw [show (m:ℂ)*phase (2*w*x)*(phase (-w*x)*((cos (π*x):ℂ) + (w:ℂ)/(π:ℂ) * (sin (π*x):ℂ)*I)) =
    ↑m*(phase (2*w*x)*phase (-w*x))*((cos (π*x):ℂ) + (w:ℂ)/(π:ℂ) * (sin (π*x):ℂ)*I) by ring,
    times,show 2*w*x+-w*x = w*x by ring]
  have r : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

end ClockFlow.Transport.Pulse
