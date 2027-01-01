import SliceDeform
import PeriodicSpace
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Two independently prescribed first jets of a periodic time graph

Use one coordinate separating the two torus points. A cubic polynomial makes
the value mask stationary at both ends, so its derivative never perturbs the
prescribed slopes. All smallness conditions will be imposed after fixing the pair.
-/

noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- Separation on the torus, independent of the chosen lifts. -/
def SlopeSeparated (x y : X) : Prop := ∃ k : Fin 3, Real.cos (x k - y k) ≠ 1

theorem slopeSeparated_iff (x y : X) :
    SlopeSeparated x y ↔ ¬ ∀ i : Fin 3, ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = x i - y i := by
  simp only [SlopeSeparated, ← Real.cos_eq_one_iff, not_forall]

/-- The continuous covector with the specified three components. -/
def slopeCov (p : X) : Cov := ∑ i, p i • (ContinuousLinearMap.proj i : Cov)

theorem slopeCov_apply (p v : X) : slopeCov p v = dotProduct p v := by
  simp only [slopeCov, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

private def wave (x : X) (t : ℝ) (p z : X) : ℝ :=
  t + ∑ i, p i * Real.sin (z i - x i)

private theorem wave_at (x : X) (t : ℝ) (p : X) :
    HasFDerivAt (wave x t p) (slopeCov p) x := by
  unfold wave slopeCov
  apply HasFDerivAt.const_add
  apply HasFDerivAt.fun_sum
  intro i _
  simpa only [sub_self, Real.cos_zero, one_smul] using
    (((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (x i)).sin.const_mul (p i))

private theorem wave_diff (x : X) (t : ℝ) (p z : X) :
    DifferentiableAt ℝ (wave x t p) z := by
  unfold wave
  fun_prop

private theorem wave_periodic (x : X) (t : ℝ) (p : X) (i : Fin 3) :
    Function.Periodic (wave x t p) ((2 * Real.pi) • TorusSpace.axis i) := by
  intro z
  unfold wave
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [TorusSpace.axis, h, add_sub_right_comm, Real.sin_add_two_pi]
  · simp [TorusSpace.axis, h]

private def phase (x y : X) (k : Fin 3) (z : X) : ℝ :=
  (1 - Real.cos (z k - y k)) / (1 - Real.cos (x k - y k))

private def cubic (u : ℝ) : ℝ := 3 * u ^ 2 - 2 * u ^ 3

private def mask (x y : X) (k : Fin 3) : X → ℝ := cubic ∘ phase x y k

private theorem phase_smooth (x y : X) (k : Fin 3) : ContDiff ℝ ∞ (phase x y k) := by
  unfold phase
  apply ContDiff.div_const
  fun_prop

private theorem mask_smooth (x y : X) (k : Fin 3) : ContDiff ℝ ∞ (mask x y k) :=
  (show ContDiff ℝ ∞ cubic by unfold cubic; fun_prop).comp (phase_smooth x y k)

private theorem mask_periodic (x y : X) (k i : Fin 3) :
    Function.Periodic (mask x y k) ((2 * Real.pi) • TorusSpace.axis i) := by
  intro z
  by_cases h : i = k
  · simp [mask, phase, TorusSpace.axis, h, add_sub_right_comm, Real.cos_add_two_pi]
  · simp [mask, phase, TorusSpace.axis, h]

private theorem mask_flat (x y : X) (k : Fin 3) (z : X)
    (h : phase x y k z = 1 ∨ phase x y k z = 0) :
    HasFDerivAt (mask x y k) (0 : Cov) z := by
  have hc : HasDerivAt cubic 0 (phase x y k z) := by
    have hd := hasDerivAt_id' (phase x y k z)
    have he := ((hd.pow 2).const_mul 3).sub ((hd.pow 3).const_mul 2)
    rcases h with h | h <;> rw [h] at he ⊢ <;> norm_num [cubic] at he ⊢ <;> exact he
  have hp := ((phase_smooth x y k).differentiable (by simp) z).hasFDerivAt
  simpa only [zero_smul, mask] using hc.comp_hasFDerivAt z hp

variable {x y : X} {k : Fin 3}

private theorem phase_left (h : Real.cos (x k - y k) ≠ 1) : phase x y k x = 1 :=
  div_self (sub_ne_zero.mpr h.symm)

private theorem phase_right (x y : X) (k : Fin 3) : phase x y k y = 0 := by
  simp [phase]

private theorem mask_left (h : Real.cos (x k - y k) ≠ 1) : mask x y k x = 1 := by
  norm_num [mask, phase_left h, cubic]

private theorem mask_right (x y : X) (k : Fin 3) : mask x y k y = 0 := by
  norm_num [mask, phase_right, cubic]

/-- The parameter triple is the second time and the two spatial slopes. -/
def slopeTime (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) (z : X) : ℝ :=
  mask x y k z * wave x t a.2.1 z + (1 - mask x y k z) * wave y a.1 a.2.2 z

theorem slopeTime_joint (x y : X) (k : Fin 3) (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (slopeTime x y k t)) := by
  have hm : ContDiff ℝ ∞ (fun u : (ℝ × X × X) × X => mask x y k u.2) :=
    (mask_smooth x y k).comp contDiff_snd
  unfold Function.uncurry slopeTime wave
  exact (hm.mul (by fun_prop)).add ((contDiff_const.sub hm).mul (by fun_prop))

private theorem smooth_section {F : (ℝ × X × X) → X → ℝ}
    (h : ContDiff ℝ ∞ (Function.uncurry F)) (a : ℝ × X × X) : ContDiff ℝ ∞ (F a) :=
  h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun z : X => (a, z)))

theorem slopeTime_smooth (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) :
    ContDiff ℝ ∞ (slopeTime x y k t a) :=
  smooth_section (slopeTime_joint x y k t) a

theorem slopeTime_periodic (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) (i : Fin 3) :
    Function.Periodic (slopeTime x y k t a) ((2 * Real.pi) • TorusSpace.axis i) := by
  intro z
  unfold slopeTime
  rw [mask_periodic x y k i z, wave_periodic x t a.2.1 i z, wave_periodic y a.1 a.2.2 i z]

theorem slopeTime_zero (x y : X) (k : Fin 3) (t : ℝ) :
    slopeTime x y k t (t, 0, 0) = fun _ => t := by
  funext z
  simp [slopeTime, wave]
  ring

theorem slopeTime_left (h : Real.cos (x k - y k) ≠ 1) (t : ℝ) (a : ℝ × X × X) :
    slopeTime x y k t a x = t := by
  simp [slopeTime, mask_left h, wave]

theorem slopeTime_right (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) :
    slopeTime x y k t a y = a.1 := by
  simp [slopeTime, mask_right, wave]

theorem slopeTime_hasFDerivAt_left (h : Real.cos (x k - y k) ≠ 1) (t : ℝ) (a : ℝ × X × X) :
    HasFDerivAt (slopeTime x y k t a) (slopeCov a.2.1) x := by
  have hm := mask_flat x y k x (.inl (phase_left h))
  simpa only [slopeTime, mask_left h, sub_self, neg_zero, zero_smul, one_smul,
    smul_zero, add_zero] using (hm.fun_mul (wave_at x t a.2.1)).fun_add
      ((hm.const_sub 1).fun_mul (wave_diff y a.1 a.2.2 x).hasFDerivAt)

theorem slopeTime_hasFDerivAt_right (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) :
    HasFDerivAt (slopeTime x y k t a) (slopeCov a.2.2) y := by
  have hm := mask_flat x y k y (.inr (phase_right x y k))
  simpa only [slopeTime, mask_right, sub_zero, neg_zero, zero_smul, one_smul,
    smul_zero, zero_add, add_zero] using (hm.fun_mul (wave_diff x t a.2.1 y).hasFDerivAt).fun_add
      ((hm.const_sub 1).fun_mul (wave_at y a.1 a.2.2))

theorem slopeTime_fderiv_left (h : Real.cos (x k - y k) ≠ 1) (t : ℝ) (a : ℝ × X × X) (v : X) :
    fderiv ℝ (slopeTime x y k t a) x v = dotProduct a.2.1 v := by
  rw [(slopeTime_hasFDerivAt_left h t a).fderiv, slopeCov_apply]

theorem slopeTime_fderiv_right (x y : X) (k : Fin 3) (t : ℝ) (a : ℝ × X × X) (v : X) :
    fderiv ℝ (slopeTime x y k t a) y v = dotProduct a.2.2 v := by
  rw [(slopeTime_hasFDerivAt_right x y k t a).fderiv, slopeCov_apply]

#print axioms slopeSeparated_iff
#print axioms slopeTime_joint
#print axioms slopeTime_smooth
#print axioms slopeTime_periodic
#print axioms slopeTime_zero
#print axioms slopeTime_left
#print axioms slopeTime_right
#print axioms slopeTime_fderiv_left
#print axioms slopeTime_fderiv_right

end ADM.Slice
