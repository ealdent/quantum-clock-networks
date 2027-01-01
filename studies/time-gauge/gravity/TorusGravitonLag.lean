import TorusGravitonPhase
import TorusGravitonImag

/-! # The scale derivative and the finite-band mean phase -/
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

def launchRate (s c : ℝ) := (scale s c)⁻¹

theorem launchRate_eq (s c : ℝ) : launchRate s c = (-c/4) * exp s := by
  rw [launchRate,scale,Real.exp_neg,mul_inv,inv_inv,inv_div]
  ring

theorem launchRate_ne (s : ℝ) (hc : c ≠ 0) : launchRate s c ≠ 0 :=
  inv_ne_zero (scale_ne s hc)

theorem scaled_gain (hc : c ≠ 0) (s : ℝ) (i : Site) :
    launchRate s c * gain s c i = siteFreq i :=
  inv_mul_cancel_left₀ (scale_ne s hc) _

def phaseLag (s c t : ℝ) := 2 * scale s c * (1 - exp (-t))

def averageCos (n : ℕ) (l : ℝ) :=
  ((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, cos (l*siteFreq i)

theorem lag_mul (s c t : ℝ) (i : Site) :
    phaseLag s c t * siteFreq i = 2 * waveAngle (gain s c i) t := by
  unfold phaseLag waveAngle gain scale
  ring

theorem average_abs (hn : 0 < n) {f : Site → ℝ} {b : ℝ}
    (hf : ∀ i ∈ wedge n, |f i| ≤ b) :
    |((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, f i| ≤ b := by
  have hp : 0 < ((wedge n).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (wedge_nonempty hn)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
  have he := (Finset.abs_sum_le_sum_abs f (wedge n)).trans (Finset.sum_le_sum hf)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact (inv_mul_le_iff₀ hp).mpr he

theorem phase_bound (hc : c ≠ 0) (s t : ℝ) (hn : 0 < n) :
    |phaseSignal s c n t| ≤ 2 * |launchRate s c| := by
  apply average_abs hn
  intro i _
  have h := (Complex.abs_im_le_norm _).trans (v_bound (gain_ne hc s i) t)
  rw [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero] at h
  have hk := abs_pos.mpr (gain_ne hc s i)
  rw [← scaled_gain hc s i,mul_assoc,abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mp h) (abs_nonneg _)).trans_eq ?_
  ring

#print axioms launchRate_eq
#print axioms launchRate_ne
#print axioms scaled_gain
#print axioms lag_mul
#print axioms phase_bound

end ADM.Quantum.Osgood.Pair
