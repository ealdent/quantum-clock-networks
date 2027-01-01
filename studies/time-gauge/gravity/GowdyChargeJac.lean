import GowdyChargeJacPass

/-! # Charged Jacobi equations for every oscillator input

Both equations hold coefficientwise. There is no domain restriction
on the input and no assertion of differentiability in Hilbert norm.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

private def evolutionRow (d j : ℕ) (w t : ℝ) : Oscillator →L[ℂ] ℂ :=
  (link d j / 2) • coordinate (j-1) - (link d (j+1) / 2) • coordinate (j+1) -
    (Complex.I * ((j:ℂ)+(d:ℂ)/2) * (w:ℂ) * (Real.exp t:ℂ)) • coordinate j

private theorem evolutionRow_apply (d j : ℕ) (w t : ℝ) (y : Oscillator) :
    evolutionRow d j w t y = row d w t y j := by
  simp only [evolutionRow,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    coordinate_apply,smul_eq_mul,row]

private theorem evolutionRow_continuous (d j : ℕ) (w : ℝ) :
    Continuous (evolutionRow d j w) := by
  unfold evolutionRow
  exact continuous_const.sub ((continuous_const.mul
    (Complex.continuous_ofReal.comp Real.continuous_exp)).smul continuous_const)

private theorem transport_joint (d : ℕ) (w a : ℝ) :
    Continuous (fun p : ℝ × Oscillator => evolve d w a p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × Oscillator => ((w,a,p.1),p.2)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  simpa only [Function.comp_def] using (evolve_joint d).comp hp

private theorem evolutionRow_label (d j : ℕ) (w a : ℝ) (z : Labels) (b : ℝ) :
    HasDerivAt (fun t => evolve d w a t (state d z) j)
      (evolutionRow d j w b (evolve d w a b (state d z))) b := by
  simp only [evolutionRow_apply,evolve_state,lp.coeFn_smul]
  exact amp_deriv d w a b z j

theorem evolve_integral (d : ℕ) (w a b : ℝ) (x : Oscillator) (j : ℕ) :
    (∫ t in a..b, row d w t (evolve d w a t x) j) = evolve d w a b x j - x j := by
  simpa only [evolutionRow_apply,evolve_self] using
    state_coeff_integral d j (evolve d w a) (evolutionRow d j w)
      (transport_joint d w a) (evolutionRow_continuous d j w) (evolutionRow_label d j w a) a b x

theorem evolve_coeff_deriv (d : ℕ) (w a b : ℝ) (x : Oscillator) (j : ℕ) :
    HasDerivAt (fun t => evolve d w a t x j) (row d w b (evolve d w a b x) j) b := by
  simpa only [evolutionRow_apply] using
    state_coeff_deriv d j (evolve d w a) (evolutionRow d j w)
      (transport_joint d w a) (evolutionRow_continuous d j w) (evolutionRow_label d j w a) b x

private def positionRow (d j : ℕ) : Oscillator →L[ℂ] ℂ :=
  (Complex.I/2) • ((2*(j:ℂ)+(d:ℂ)+1) • coordinate j +
    link d j • coordinate (j-1) + link d (j+1) • coordinate (j+1))

private theorem positionRow_apply (d j : ℕ) (y : Oscillator) :
    positionRow d j y = pushRow d y j := by
  simp only [positionRow,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    coordinate_apply,smul_eq_mul,pushRow]

private theorem positionRow_label (d j : ℕ) (z : Labels) (g : ℝ) :
    HasDerivAt (fun t => shift d t (state d z) j) (positionRow d j (shift d g (state d z))) g := by
  simp only [positionRow_apply,shift_state]
  exact push_amp_deriv d g z j

theorem shift_integral (d : ℕ) (g : ℝ) (x : Oscillator) (j : ℕ) :
    (∫ t in (0:ℝ)..g, pushRow d (shift d t x) j) = shift d g x j - x j := by
  simpa only [positionRow_apply,shift_zero] using
    state_coeff_integral d j (shift d) (fun _ => positionRow d j)
      (shift_joint d) continuous_const (positionRow_label d j) 0 g x

theorem shift_coeff_deriv (d : ℕ) (g : ℝ) (x : Oscillator) (j : ℕ) :
    HasDerivAt (fun t => shift d t x j) (pushRow d (shift d g x) j) g := by
  simpa only [positionRow_apply] using
    state_coeff_deriv d j (shift d) (fun _ => positionRow d j)
      (shift_joint d) continuous_const (positionRow_label d j) g x

#print axioms evolve_integral
#print axioms evolve_coeff_deriv
#print axioms shift_integral
#print axioms shift_coeff_deriv

end ADM.Gowdy.VolumeUV.Charged
