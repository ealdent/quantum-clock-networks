import TorusGravitonExpansion

/-! # An expansion signal continuous through zero elapsed scale -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open Real (cos cosh)
variable {n : ℕ}

def drift (s c t : ℝ) : ℝ := launchRate s c * (1-exp t) / (2*cosh t^2)

def spanLag (s c a : ℝ) : ℝ := 2 * |scale s c| * (1+exp a)

theorem offset_bound (ht : |t| ≤ a) : |1-exp (-t)| ≤ 1+exp a := by
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_of_pos (Real.exp_pos _)]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr ((neg_le_abs t).trans ht))

theorem lag_bound (s c : ℝ) (ht : |t| ≤ a) : |phaseLag s c t| ≤ spanLag s c a := by
  rw [phaseLag,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (offset_bound ht) (by positivity)

theorem drift_split (hc : c ≠ 0) (s t W : ℝ) :
    (1-exp (-t)) * (launchRate s c * (W-exp t)/(2*cosh t^2)) - drift s c t =
      launchRate s c^2 / (4 * cosh t^2) * (phaseLag s c t * W) := by
  have hn := scale_ne s hc
  have hp := Real.cosh_pos t
  rw [drift,phaseLag,launchRate,Real.exp_neg]
  field_simp
  ring

def phaseBias (s c a : ℝ) (n : ℕ) :=
  (1+exp a) * (4*launchRate s c^2 / (n:ℝ)^5) +
    launchRate s c^2 / 4 * ((spanLag s c a ^ 2 + 4*Real.pi) / (n:ℝ))

theorem phase_bias (hc : c ≠ 0) (ht : |t| ≤ a) (hn : 0 < n)
    (hd : |launchRate s c| ≤ (n:ℝ)^5) (hl : 2*spanLag s c a/(n:ℝ) ≤ Real.pi) :
    |(1-exp (-t)) * phaseSignal s c n t - drift s c t| ≤ phaseBias s c a n := by
  let l := phaseLag s c t
  let b := launchRate s c * (averageCos n l - exp t) / (2*cosh t^2)
  have ho := wedge_cos_weighted_bound hn (lag_bound s c ht) hl 0
  simp only [add_zero] at ho
  have hmain : |l * averageCos n l| ≤ (spanLag s c a^2 + 4*Real.pi) / (n:ℝ) := ho
  have h1 : 0 < cosh t := Real.cosh_pos t
  have h2 : 1 ≤ cosh t ^ 2 := one_le_pow₀ (Real.one_le_cosh t)
  refine (abs_sub_le _ ((1-exp (-t))*b) _).trans (add_le_add ?_ ?_)
  · rw [← mul_sub,abs_mul]
    exact mul_le_mul (offset_bound ht) (phase_expansion hc t hd) (abs_nonneg _) (by positivity)
  · rw [show (1-exp (-t))*b - drift s c t =
        launchRate s c^2 / (4*cosh t^2) * (l * averageCos n l) from
        drift_split hc s t (averageCos n l),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ launchRate s c^2 / (4*cosh t^2))]
    exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      (by linarith only [h2])) hmain (abs_nonneg _) (by positivity)

#print axioms offset_bound
#print axioms lag_bound
#print axioms drift_split
#print axioms phase_bias

end ADM.Quantum.Osgood.Pair
