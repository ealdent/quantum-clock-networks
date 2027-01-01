import SliceWaveSharpCone
import SliceWaveSharpBudget

/-! # Positive-frequency amplitudes and the antisymmetric kernel -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open LocalAction.Torus (chord chord_symm)
variable {δ : ℝ}

def base (δ : ℝ) (k : Momentum) : ℂ :=
  (∏ i, coeff δ (k i)) / (Real.sqrt (2*freq k) : ℂ)

def amplitude (δ t : ℝ) (x : X) (k : Momentum) : ℂ :=
  base δ k * phase (freq k*t + angle k x)

theorem base_sq (δ : ℝ) (k : Momentum) : ‖base δ k‖^2 = mass δ k := by
  rw [base,norm_div,norm_prod,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,← Finset.prod_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (freq_pos _).le)]
  rfl

theorem amplitude_sq (δ t : ℝ) (x : X) (k : Momentum) : ‖amplitude δ t x k‖^2 = mass δ k := by
  rw [amplitude,norm_mul,phase_norm,mul_one,base_sq]

theorem amplitude_sum (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    Summable (fun k => ‖amplitude δ t x k‖^2) := by
  simp only [amplitude_sq]
  exact mass_summable hd hu

def zeroAmp (t : ℝ) : ℂ := (1 / (Real.sqrt 2:ℂ)) * phase t

theorem amplitude_zero (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    amplitude δ t x 0 = zeroAmp t := by
  simp [amplitude,base,zeroAmp,angle,coeff_zero hd hu,freq_zero]

theorem amplitude_move (δ t : ℝ) (x y : X) (k : Momentum) :
    amplitude δ t (x+y) k = phase (angle k x) * amplitude δ t y k := by
  rw [amplitude,amplitude,angle_add,add_left_comm,phase_add]
  ring

theorem amplitude_evolve (δ r t : ℝ) (x : X) (k : Momentum) :
    amplitude δ (r+t) x k = phase (freq k*r) * amplitude δ t x k := by
  rw [amplitude,amplitude,mul_add,add_assoc,phase_add]
  ring

def link (a b : Momentum → ℂ) (k : Momentum) : ℂ := conj (a k) * b k

def skew (a b : Momentum → ℂ) (k : Momentum) : ℂ := link a b k - link b a k

theorem link_eq (δ r t : ℝ) (x y : X) (k : Momentum) :
    link (amplitude δ r x) (amplitude δ t y) k =
      (mass δ k:ℂ) * phase (freq k*(t-r)+angle k (y-x)) := by
  rw [link,amplitude,amplitude,angle_sub,show freq k*(t-r)+(angle k y-angle k x) =
    -(freq k*r+angle k x)+(freq k*t+angle k y) by ring,phase_add (-(_+_)),phase_neg,map_mul,
    ← base_sq,Complex.ofReal_pow,← Complex.conj_mul']
  ring

theorem link_sum (hd : 0 < δ) (hu : δ ≤ 1) (r t : ℝ) (x y : X) :
    Summable (link (amplitude δ r x) (amplitude δ t y)) := by
  refine Summable.of_norm_bounded (mass_summable hd hu) fun k => ?_
  rw [link_eq,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mass_nonneg _ _)]

theorem link_flip (δ r t : ℝ) (x y : X) (k : Momentum) :
    link (amplitude δ r x) (amplitude δ t y) k -
    link (amplitude δ t y) (amplitude δ r x) (-k) =
      Complex.I * kernel δ (t-r) (y-x) k := by
  rw [link_eq,link_eq,freq_neg,angle_neg,← angle_flip,neg_sub,
    show mass δ (-k) = mass δ k by rw [mass,mass,sizes_neg,freq_neg],
    show freq k * (r-t) = -(freq k*(t-r)) by ring,phase_add,phase_add]
  have key (s : ℝ) : phase s - phase (-s) = 2 * (Real.sin s:ℂ) * Complex.I := by
    simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [show ∀ a b c d : ℂ, a*(b*d)-a*(c*d) = a*(b-c)*d by intros; ring,key]
  unfold mass kernel waveTime
  push_cast
  have hf : (freq k:ℂ) ≠ 0 := by exact_mod_cast (freq_pos k).ne'
  field_simp

theorem skew_zero_mode (r t : ℝ) :
    conj (zeroAmp r) * zeroAmp t - conj (zeroAmp t) * zeroAmp r =
      Complex.I * (Real.sin (t-r):ℂ) := by
  simpa [link,amplitude_zero (δ:=1) zero_lt_one le_rfl,kernel,
    sizes_zero (δ:=1) zero_lt_one le_rfl,waveTime,angle,phase,freq_zero]
    using link_flip 1 r t 0 0 0

theorem skew_local (hd : 0 < δ) (hu : δ ≤ 1) {r t : ℝ} {x y : X}
    (h : δ + |t-r|/2 < chord x y) :
    HasSum (skew (amplitude δ r x) (amplitude δ t y)) 0 := by
  rw [chord_symm] at h
  have hk := (cone_zero hd hu h).mul_left Complex.I
  rw [mul_zero] at hk
  let a := amplitude δ r x
  let b := amplitude δ t y
  have ha := link_sum hd hu r t x y
  have hb := link_sum hd hu t r y x
  have hh : HasSum (fun k => link a b k - link b a (-k)) 0 :=
    hk.congr_fun fun k => link_flip δ r t x y k
  have hz : (∑' k, link a b k) - ∑' k, link b a k = 0 := by
    have hk' := ha.hasSum.sub ((Equiv.neg Momentum).hasSum_iff.mpr hb.hasSum)
    exact hk'.unique hh
  exact hz ▸ ha.hasSum.sub hb.hasSum

#print axioms skew_local
#print axioms amplitude_sum
#print axioms skew_zero_mode
end ADM.Slice.WaveSharp
