import TorusFluctShearBound

/-! # Removing the shear clip costs only order nine fourths, globally -/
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

theorem square_clip (ha : 0 < a) (x : ℝ) :
    |(single a x)^2 - x^2| ≤ (2/a)^((1:ℝ)/4) * |x|^((9:ℝ)/4) := by
  rcases le_or_gt (x^2) (a^2/4) with h|h
  · rw [single,TorusAtlas.Clip.identity_on ha h,sub_self,abs_zero]
    positivity
  have hx : 1 ≤ 2/a*|x| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_abs]
    linarith
  have hc : (single a x)^2 ≤ x^2 := sq_le_sq.mpr (TorusAtlas.Clip.contract _ _ _)
  have hr := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/4)
  rw [abs_of_nonpos (sub_nonpos.mpr hc)]
  refine (show -((single a x)^2-x^2) ≤ x^2 by linarith only [sq_nonneg (single a x)]).trans ?_
  refine (le_mul_of_one_le_right (sq_nonneg x) hr).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (abs_nonneg x),
    show (9:ℝ)/4 = ↑(2:ℕ) + (1:ℝ)/4 by norm_num,
    Real.rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by norm_num),
    Real.rpow_natCast,sq_abs]
  ring

def clipPrice (s a c : ℝ) (ρ : TorusQuantum.Width) :=
  |speedFactor c (s-a)| / 2 * (2/a)^((1:ℝ)/4) * gain ρ ^ ((9:ℝ)/4)

theorem clipPrice_nn (s c : ℝ) (ha : 0 < a) (ρ : TorusQuantum.Width) :
    0 ≤ clipPrice s a c ρ := by
  have := gain_pos ρ
  unfold clipPrice
  positivity

def linearPrice (c r : ℝ) (ρ : TorusQuantum.Width) :=
  (-4/c) * exp (-(3*r)) * ρ.val^2

theorem raw_square (c r : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    (z : Labels) :
    speedFactor c r / 2 * rawMomentum β ρ j z ^2 =
      (β.unit^2 * linearPrice c r ρ) * (2 * (z (.inl j)).im^2) := by
  rw [rawMomentum,speedFactor,linearPrice,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),neg_mul]
  ring

theorem clip_error (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (ht : |t| ≤ a) (z : Labels) :
    |speedFactor c (s+t) / 2 * ((phasePoint β ρ w t z).2.2.1 j)^2 -
      (β.unit^2 * linearPrice c (s+t) ρ) * (2 * (z (.inl j)).im^2)| ≤
    clipPrice s a c ρ * (β.unit * ‖z (.inl j)‖)^((9:ℝ)/4) := by
  have hm := β.positive
  have ha := w.pos
  have hg := gain_pos ρ
  have h : (phasePoint β ρ w t z).2.2.1 j = single a (rawMomentum β ρ j z) := rfl
  rw [← raw_square,h,← mul_sub,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (speedFactor_bound c (point_mem β ρ w ht z))
    (by norm_num : (0:ℝ) ≤ 2)) (square_clip ha _) (abs_nonneg _) (by positivity)).trans ?_
  have hq := Real.rpow_le_rpow (abs_nonneg _) (raw_gain β ρ j z)
    (by norm_num : (0:ℝ) ≤ 9/4)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ (2/a)^((1:ℝ)/4))) (by positivity : 0 ≤ |speedFactor c (s-a)|/2)).trans_eq ?_
  rw [mul_assoc (gain ρ), Real.mul_rpow hg.le (by positivity),clipPrice]
  ring

#print axioms square_clip
#print axioms raw_square
#print axioms clip_error

end ADM.Quantum.Osgood.Noise
