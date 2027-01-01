import TorusCanonicalPatchGain
import TorusCanonicalDecoder
import TorusCanonicalKickCompact

/-! # Stability after the bounded sinusoidal readout -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Set
open scoped Real
open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal.Smear (Profile)
open Measurement (epoch)
variable {δ q s c a radius ε : ℝ} {p : Profile δ} {b : Slot}
set_option maxHeartbeats 800000

private theorem patch_sine {x y : ℝ} (hx : |x| ≤ π/4) (hy : |y| ≤ π/4) :
    Real.cos (π/4)*|x-y| ≤ |Real.sin x-Real.sin y| := by
  have hd (r : ℝ) (hr : r ∈ interior (Icc (-(π/4)) (π/4))) :
      Real.cos (π/4) ≤ deriv Real.sin r := by
    rw [(Real.hasDerivAt_sin r).deriv,← Real.cos_abs r]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith only [Real.pi_pos]) (abs_le.mpr (show r ∈ Icc (-(π/4)) (π/4) from interior_subset hr))
  have h := (convex_Icc (-(π/4)) (π/4)).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn hd
  rcases le_total y x with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (h y (abs_le.mp hy) x (abs_le.mp hx) he).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (Real.sin x),abs_of_nonneg (sub_nonneg.mpr he)]
  exact (h x (abs_le.mp hx) y (abs_le.mp hy) he).trans (le_abs_self _)

variable (S : Scan p b)

def Scan.patchCode (q s c t : ℝ) (i : Fin 5) : ℝ :=
  Real.sin (S.patchScale * S.mean (S.patch q i) (epoch s c t))

theorem Scan.patchCode_continuous (q s c : ℝ) : Continuous (S.patchCode q s c) := by
  have hn (x y : ℝ) : Continuous fun t =>
      Real.sin (S.patchScale * S.mean (S.position x y) (epoch s c t)) := by
    have hc := Kick.epoch_continuous s c
    simp_rw [S.mean_eq]
    fun_prop
  apply continuous_pi
  intro j
  fin_cases j
  · exact hn 0 0
  · exact hn q 0
  · exact hn (-q) 0
  · exact hn 0 q
  · exact hn 0 (-q)

def Scan.patchRate (q s c a : ℝ) :=
  amplification s c a * (S.gain * (patchCondition q / (Real.cos (π/4)*S.patchScale)))

theorem Scan.patchRate_pos (s a : ℝ) (hc : c ≠ 0) (hq : 0 < q) (hq' : q < π) :
    0 < S.patchRate q s c a := by
  have hh : 0 < Real.cos (π/4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  exact mul_pos (amplification_pos s a hc) (mul_pos S.gain_pos
    (div_pos (patchCondition_pos hq hq') (mul_pos hh S.patchScale_pos)))

/-- Global inverse sensitivity on the chart window, even across many turns. -/
theorem Scan.patch_inverse (s : ℝ) (hc : c ≠ 0) (hq : 0 < q) (hq' : q < π)
    (t r : Reading a) :
    |t.val-r.val| ≤ S.patchRate q s c a * dist (S.patchCode q s c t) (S.patchCode q s c r) := by
  have hh : 0 < Real.cos (π/4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have hbound (i : Fin 5) :
      |S.mean (S.patch q i) (epoch s c t) - S.mean (S.patch q i) (epoch s c r)| ≤
        dist (S.patchCode q s c t) (S.patchCode q s c r) / (Real.cos (π/4)*S.patchScale) := by
    have h := patch_sine (S.patch_cap q (epoch s c t) i) (S.patch_cap q (epoch s c r) i)
    rw [← mul_sub,abs_mul,abs_of_pos S.patchScale_pos,← mul_assoc] at h
    rw [le_div_iff₀ (mul_pos hh S.patchScale_pos),mul_comm]
    refine h.trans ?_
    simpa only [Real.dist_eq,Scan.patchCode] using
      dist_le_pi_dist (S.patchCode q s c t) (S.patchCode q s c r) i
  refine (ideal_gain s hc r.property t.property).trans ?_
  rw [ideal,ideal,← S.patch_exact hq hq',← S.patch_exact hq hq']
  refine (mul_le_mul_of_nonneg_left (S.patchPhases_le hq hq' hbound)
    (amplification_pos s a hc).le).trans_eq ?_
  unfold Scan.patchRate
  ring

#print axioms Scan.patchCode_continuous
#print axioms Scan.patchRate_pos
#print axioms Scan.patch_inverse
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
