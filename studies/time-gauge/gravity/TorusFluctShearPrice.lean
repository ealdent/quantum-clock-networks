import TorusFluctShearClip

/-! # Uniform comparison between comoving size and the spectator energy -/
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

def costAmp (ρ : TorusQuantum.Width) (B : ℝ) := B * gain ρ ^ ((9:ℝ)/4)

def costEnv (s a : ℝ) (ρ : TorusQuantum.Width) (B : ℝ) :=
  B * timeBudget s a ^ ((5:ℝ)/8) * gain ρ

theorem costAmp_nn (ρ : TorusQuantum.Width) (hB : 0 ≤ B) :
    0 ≤ costAmp ρ B := by
  have := gain_pos ρ
  unfold costAmp
  positivity

theorem costEnv_nn (s a : ℝ) (ρ : TorusQuantum.Width) (hB : 0 ≤ B) :
    0 ≤ costEnv s a ρ B := by
  have := gain_pos ρ
  have := timeBudget_pos s a
  unfold costEnv
  positivity

theorem perturbation_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (j : Fin 5) (ht : |t| ≤ a) (z : Labels) (hB : 0 ≤ B) :
    B * sizeTT (phasePoint β ρ w t z) ^ ((5:ℝ)/4) * amplitude j (phasePoint β ρ w t z) ≤
      costAmp ρ B * (β.unit * ‖z (.inl j)‖)^((9:ℝ)/4) +
      costEnv s a ρ B * β.unit * ‖z (.inl j)‖ * spectator β ρ w j t z ^ ((5:ℝ)/8) := by
  let d := phasePoint β ρ w t z
  let m := β.unit * ‖z (.inl j)‖
  have hm : 0 ≤ m := mul_nonneg β.positive.le (norm_nonneg _)
  have hd : d ∈ domain s a := point_mem β ρ w ht z
  have hE := spectator_nonnegative β ρ w j t z
  have he := timeBudget_pos s a
  have hg := gain_pos ρ
  have hv := head_le β ρ w j t z
  rw [mul_assoc (gain ρ)] at hv
  have hs : sizeTT d ^ ((5:ℝ)/4) ≤ (timeBudget s a * spectator β ρ w j t z)^((5:ℝ)/8) +
      (gain ρ * m)^((5:ℝ)/4) := by
    rw [spectator,energy,point_freeze]
    exact (mass_power hd j).trans (add_le_add le_rfl
      (Real.rpow_le_rpow (amplitude_nonneg _ _) hv (by norm_num)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs hB) hv (amplitude_nonneg _ _)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow he.le hE,Real.mul_rpow hg.le hm,costAmp,costEnv,
    show (9:ℝ)/4 = 1 + (5:ℝ)/4 by norm_num,
    Real.rpow_one_add' hg.le (by norm_num),Real.rpow_one_add' hm (by norm_num)]
  unfold m
  ring

#print axioms costAmp_nn
#print axioms costEnv_nn
#print axioms perturbation_bound

end ADM.Quantum.Osgood.Noise
