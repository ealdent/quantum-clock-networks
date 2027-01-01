import TorusGravitonSurveyRapid
import TorusGravitonSurveyBias
import TorusGravitonSurveyMeter

/-! # Calibrating the imaginary quadrature for arbitrary launch times -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

/-- The finite-frequency correction must be evaluated at the trial launch itself. -/
def correction (m : ℕ) (r : Scene) : ℝ :=
  ((wedge m).card:ℝ)⁻¹ * ∑ i ∈ wedge m, siteFreq i *
    (disk (r.1.1 * siteFreq i) r.1.2.1 r.1.2.2).im

theorem correction_continuous {U : Set Scene} (hk : ∀ r ∈ U, r.1.1 ≠ 0) (m : ℕ) :
    ContinuousOn (correction m) U := by
  apply continuousOn_const.mul
  apply continuousOn_finset_sum
  intro i _ r hr
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.mul
  have he : ContinuousAt (fun z : Scene => (z.1.1 * siteFreq i,z.1.2)) r := by fun_prop
  have hd : ContinuousAt (fun z : Scene => disk (z.1.1 * siteFreq i) z.1.2.1 z.1.2.2) r :=
    (disk_continuousAt (z:=(r.1.1 * siteFreq i,r.1.2))
      (mul_ne_zero (hk r hr) (siteFreq_pos i).ne')).comp
      (f:=fun z : Scene => (z.1.1 * siteFreq i,z.1.2)) he
  exact Complex.continuous_im.continuousAt.comp
    (f:=fun z : Scene => disk (z.1.1 * siteFreq i) z.1.2.1 z.1.2.2) hd

theorem reference {p : Scene} (hk : p.1.1 ≠ 0) (hx : p.1.2.1 = 0) (m : ℕ) :
    correction m p = phaseSignal 0 (-4/p.1.1) m p.1.2.2 := by
  rw [correction,phaseSignal,hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [disk_zero _ _ (mul_ne_zero hk (siteFreq_pos i).ne')]
  change _ = siteFreq i * (v (scale 0 (-4/p.1.1) * siteFreq i) _).im
  rw [scale_of_rate hk]

def lateral (m : ℕ) (r : Scene) (i : Site) : ℂ :=
  factor m i * disk (r.1.1 * siteFreq i) r.1.2.1 r.1.2.2

theorem correction_eq (r : Scene) (hm : 0 < m) :
    correction m r = amplifier m * (mean (wedge m) (lateral m r)).re := by
  rw [mean,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,
    mul_left_comm,Finset.mul_sum,correction]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lateral,factor,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  simp only [Complex.neg_re,Complex.I_re,Complex.ofReal_im,Complex.neg_im,Complex.I_im,
    Complex.ofReal_re,neg_zero,zero_mul,mul_zero,sub_zero,zero_add,neg_mul,one_mul,
    zero_sub,neg_neg]
  rw [← mul_assoc,mul_div_cancel₀ _ (amp_pos hm).ne']

theorem correction_bound (r : Scene) (hm : 0 < m) (hu : ‖y‖ = 1)
    (hp : ∀ i ∈ wedge m, ‖down i m y -
      disk (r.1.1 * siteFreq i) r.1.2.1 r.1.2.2 • y‖ ≤ 1 / (m:ℝ)^8) :
    ‖(amplifier m:ℂ) • phaseMeter m y - (correction m r:ℂ) • y‖ ^ 2 ≤
      phaseNoise m := by
  have hb (i : Site) (hi : i ∈ wedge m) :
      ‖rotated m i y - lateral m r i • y‖ ≤ 1/(m:ℝ)^8 := by
    rw [rotated,lateral,ContinuousLinearMap.smul_apply,mul_smul,← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm hi)).trans (hp i hi)
  have ht := average_cost (B:=rotated m) (f:=lateral m r)
    (wedge_nonempty hm) hu (fun _ hi => rotated_norm hi)
    (fun _ _ _ _ hne => rotated_commute hne m) hb
  rw [correction_eq r hm,Complex.ofReal_mul,mul_smul,← smul_sub,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  have hp' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [amplifier,wedge_card,Nat.cast_pow,phaseNoise]
  field_simp
  ring

#print axioms correction_continuous
#print axioms reference
#print axioms correction_eq
#print axioms correction_bound

end ADM.Quantum.Osgood.Pair.Survey
