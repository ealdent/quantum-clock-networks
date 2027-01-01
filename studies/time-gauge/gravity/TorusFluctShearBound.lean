import TorusFluctShearMean

/-! # Exact label normalization and the size of a restored oscillator -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def gain (ρ : TorusQuantum.Width) := Real.sqrt 2 / ρ.val + Real.sqrt 2 * ρ.val

theorem gain_pos (ρ : TorusQuantum.Width) : 0 < gain ρ := by
  have h := ρ.property
  unfold gain
  positivity

def rawMomentum (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    (z : Labels) := Real.sqrt 2 * β.unit * ρ.val * (z (.inl j)).im

theorem raw_le (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5) (z : Labels) :
    |rawMomentum β ρ j z| ≤ (Real.sqrt 2 * ρ.val) * β.unit * ‖z (.inl j)‖ := by
  have hh := β.positive
  have hp := ρ.property
  rw [rawMomentum,abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2 * β.unit * ρ.val),
    mul_right_comm (Real.sqrt 2) β.unit]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)

theorem raw_gain (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5) (z : Labels) :
    |rawMomentum β ρ j z| ≤ gain ρ * β.unit * ‖z (.inl j)‖ := by
  have hh := β.positive
  have hp := ρ.property
  exact (raw_le β ρ j z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hh.le) (norm_nonneg _))

theorem head_le (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) :
    amplitude j (phasePoint β ρ w t z) ≤ gain ρ * β.unit * ‖z (.inl j)‖ := by
  have hh := β.positive
  have hp := ρ.property
  have hq : |Real.sqrt 2 * β.unit / ρ.val * (z (.inl j)).re| ≤
      (Real.sqrt 2 / ρ.val) * β.unit * ‖z (.inl j)‖ := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2 * β.unit / ρ.val),
      show Real.sqrt 2 * β.unit / ρ.val = (Real.sqrt 2 / ρ.val) * β.unit by ring]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  rw [gain,add_mul,add_mul]
  exact add_le_add ((TorusAtlas.Clip.contract _ _ _).trans hq)
    ((TorusAtlas.Clip.contract _ _ _).trans (raw_le β ρ j z))

theorem mass_power (hd : d ∈ domain s a) (j : Fin 5) :
    sizeTT d ^ ((5:ℝ)/4) ≤
      (timeBudget s a * vacuumEnergy (weaken (freeze j d))) ^ ((5:ℝ)/8) +
      amplitude j d ^ ((5:ℝ)/4) := by
  have hf : freeze j d ∈ domain s a := by
    rw [← line_zero]
    exact line_mem j hd (by norm_num)
  have hb := comoving_bound hf
  have hv := (comovingSq_pos _).trans hb
  have hh := amplitude_nonneg j d
  have hs : sizeTT d ^ 2 ≤ timeBudget s a * vacuumEnergy (weaken (freeze j d)) +
      amplitude j d ^ 2 := by
    rw [sizeTT_sq,mass_split j d,add_assoc]
    refine add_le_add hb ?_
    rw [amplitude,add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (abs_nonneg (d.2.1.1 j)) (abs_nonneg (d.2.2.1 j))]
  have hc := (Real.rpow_le_rpow (sq_nonneg _) hs (by norm_num : (0:ℝ) ≤ 5/8)).trans
    (Real.rpow_add_le_add_rpow hv (sq_nonneg _) (by norm_num) (by norm_num))
  rw [← Real.rpow_natCast_mul (sizeTT_nonneg _),← Real.rpow_natCast_mul hh,
    show (↑(2:ℕ):ℝ) * (5/8) = 5/4 by norm_num] at hc
  exact hc

#print axioms raw_gain
#print axioms head_le
#print axioms mass_power

end ADM.Quantum.Osgood.Noise
