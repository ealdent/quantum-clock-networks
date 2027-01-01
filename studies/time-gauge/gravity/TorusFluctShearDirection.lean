import TorusFluctShearLine

/-! # Cancellation of the shear oscillator at every point along the segment -/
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

def amplitude (j : Fin 5) (d : ChartState) := |d.2.1.1 j| + |d.2.2.1 j|

theorem amplitude_nonneg (j : Fin 5) (d : ChartState) : 0 ≤ amplitude j d := by
  unfold amplitude
  positivity

theorem direction_eval (A : Differential) (j : Fin 5) (d : ChartState) :
    A (direction j d) = d.2.1.1 j * A (0,basisBand (.inl j) 0,0) +
      d.2.2.1 j * A (0,0,basisBand (.inl j) 0) := by
  have hv : direction j d = d.2.1.1 j • ((0,basisBand (.inl j) 0,0) : ChartState) +
      d.2.2.1 j • ((0,0,basisBand (.inl j) 0) : ChartState) := by
    ext <;> simp [direction,basisBand]
  rw [hv,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem direction_bound (A : Differential) (j : Fin 5) (d : ChartState) :
    |A (direction j d)| ≤ magBand A (.inl j) * amplitude j d := by
  have hq : |A (0,basisBand (.inl j) 0,0)| ≤ magBand A (.inl j) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (momBand_nonneg _ _))
  have hp : |A (0,0,basisBand (.inl j) 0)| ≤ magBand A (.inl j) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left (posBand_nonneg _ _))
  rw [direction_eval,amplitude,mul_comm (magBand _ _),add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem oscillator_line (c : ℝ) (j : Fin 5) (d : ChartState) (t : ℝ) :
    oscillatorJet c (line j d t) (direction j d) = speedFactor c d.1 * t * (d.2.2.1 j)^2 := by
  rw [direction_eval,oscillator_position,oscillator_momentum]
  simp only [bandRead,lapWeight,if_true,line,restore_self]
  ring

def difference (u : Atlas s c) (j : Fin 5) (d : ChartState) (t : ℝ) :=
  (-4/c) * u.H (line j d t) - speedFactor c d.1 / 2 * ((d.2.2.1 j)^2 * t^2)

theorem difference_deriv (w : Window u a) (j : Fin 5) (hd : d ∈ domain s a)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (difference u j d) (vacuumRemainder u (line j d t) (direction j d)) t := by
  have hm := (u.analytic_H (w.inside _ (line_mem j hd ht))).differentiableAt.hasFDerivAt
  have hh := (hm.comp_hasDerivAt t (line_deriv j d t)).const_mul (-4/c)
  have hq := (((hasDerivAt_id' t).pow 2).const_mul ((d.2.2.1 j)^2)).const_mul (speedFactor c d.1 / 2)
  convert hh.sub hq using 1
  rw [vacuumRemainder,ContinuousLinearMap.sub_apply,clockJet,
    ContinuousLinearMap.smul_apply,smul_eq_mul,oscillator_line]
  ring

#print axioms direction_eval
#print axioms direction_bound
#print axioms oscillator_line
#print axioms difference_deriv

end ADM.Quantum.Osgood.Noise
