import GowdyExpansion

/-! # Phase shift of the full two-time transfer

The first row is the complex solution q = a − i b in the scaled plane.
Its carrier at high frequency is exp(−ik(t−s)). A slowly varying complex
amplitude records the difference of the inverse endpoint areas.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints
open UV
open scoped ComplexConjugate
set_option maxHeartbeats 1100000

def q (k s t : ℝ) : ℂ := (scaled k s t).a - Complex.I * (scaled k s t).b
def p (k s t : ℝ) : ℂ := (scaled k s t).c - Complex.I * (scaled k s t).d
def forward (k s t : ℝ) := (q k s t + Complex.I * p k s t)/2
def rotor (k s t : ℝ) := Complex.exp (((k*(t-s):ℝ):ℂ) * Complex.I)
def wave (k s t : ℝ) := rotor k s t * q k s t
def slow (k s t : ℝ) := rotor k s t * forward k s t
def delay (s t : ℝ) : ℝ := (1/s-1/t)/8
def residual (k s t : ℝ) : ℂ :=
  (k:ℂ) * (slow k s t-1) + Complex.I * (delay s t:ℂ)

variable {k s t : ℝ}

theorem q_norm (k s t : ℝ) : ‖q k s t‖^2 = (scaled k s t).position := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [q,Step.position,sq]

theorem rotor_norm (k s t : ℝ) : ‖rotor k s t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_error (k s t : ℝ) :
    ‖wave k s t - slow k s t‖ = ‖(scaled k s t).beta‖ := by
  have h : q k s t - forward k s t = conj (scaled k s t).beta := by
    apply Complex.ext <;> simp [q,p,forward,Step.beta] <;> ring
  rw [wave,slow,← mul_sub,norm_mul,rotor_norm,one_mul,h,RCLike.norm_conj]

theorem start (hk : 0 < k) (hs : 0 < s) : slow k s s = 1 := by
  simp [slow,rotor,forward,q,p,scaled,(launch_data hk hs 1 0).1,
    (launch_data hk hs 1 0).2,(launch_data hk hs 0 1).1,(launch_data hk hs 0 1).2,
    Complex.I_mul_I]

theorem q_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (q k s) ((k:ℂ)*p k s t) t := by
  convert (y_deriv_k (launch k s 1 0) hk ht).ofReal_comp.sub
    ((y_deriv_k (launch k s 0 1) hk ht).ofReal_comp.const_mul Complex.I) using 1
  dsimp only [p,scaled]
  push_cast
  ring

theorem p_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (p k s) (-(k:ℂ)*q k s t - q k s t/(4*k*t^2)) t := by
  convert (v_deriv (launch k s 1 0) hk ht).ofReal_comp.sub
    ((v_deriv (launch k s 0 1) hk ht).ofReal_comp.const_mul Complex.I) using 1
  dsimp only [q,scaled]
  push_cast
  ring

theorem rotor_deriv (k s t : ℝ) :
    HasDerivAt (rotor k s) (rotor k s t * (k*Complex.I)) t := by
  convert ((((hasDerivAt_id' t).sub_const s).const_mul k).ofReal_comp.mul_const
    Complex.I).cexp using 1
  simp [rotor]

theorem slow_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (slow k s) (-Complex.I * wave k s t/(8*k*t^2)) t := by
  convert (rotor_deriv k s t).mul (((q_deriv hk s ht).add
    ((p_deriv hk s ht).const_mul Complex.I)).div_const 2) using 1
  simp only [wave,Pi.add_apply]
  linear_combination -(rotor k s t * k * p k s t / 2) * Complex.I_sq

theorem residual_deriv (hk : 0 < k) (s : ℝ) (ht : 0 < t) :
    HasDerivAt (residual k s) (-Complex.I * (wave k s t - 1)/(8*t^2)) t := by
  have hd := (((hasDerivAt_id' t).inv ht.ne').const_sub (1/s)).div_const 8
  have hd' : HasDerivAt (delay s) (1/(8*t^2)) t := by
    convert hd using 1
    · funext z; simp only [delay,one_div,Pi.inv_apply]
    · field_simp
  convert (((slow_deriv hk s ht).sub_const 1).const_mul (k:ℂ)).add
    (hd'.ofReal_comp.const_mul Complex.I) using 1
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp
  ring

#print axioms q_norm
#print axioms wave_error
#print axioms slow_deriv
#print axioms residual_deriv
end ADM.Gowdy.Endpoints
