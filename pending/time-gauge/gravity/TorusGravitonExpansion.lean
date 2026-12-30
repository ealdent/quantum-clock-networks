import TorusGravitonLag

/-! # Resolving the first correction without a random-phase hypothesis -/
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

theorem phase_point (hc : c ≠ 0) (t : ℝ) (hd : |launchRate s c| ≤ (n:ℝ)^5)
    (hi : i ∈ wedge n) :
    |siteFreq i * (v (gain s c i) t).im -
      launchRate s c * (cos (phaseLag s c t * siteFreq i) - exp t) / (2*cosh t^2)| ≤
        4 * launchRate s c ^ 2 / (n:ℝ)^5 := by
  have hq := (wedge_freq hi).1
  have hk := abs_pos.mpr (gain_ne hc s i)
  have he : |launchRate s c| * |gain s c i| = siteFreq i := by
    rw [← abs_mul,scaled_gain hc,abs_of_pos (siteFreq_pos i)]
  have h1 := abs_pos.mpr (launchRate_ne s hc)
  have h2 : 1 ≤ |gain s c i| := by
    apply (mul_le_mul_iff_right₀ h1).mp
    rw [mul_one,he]
    exact hd.trans hq
  have h0 := h1.trans_le hd
  rw [lag_mul,← scaled_gain hc s i] -- only the leading frequency remains explicit
  rw [mul_assoc, mul_div_assoc,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (imag_bound_global h2 t) h1.le).trans ?_
  calc
    _ = 4 * launchRate s c^2 / siteFreq i := by
      rw [← he,← sq_abs]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) h0 hq

theorem phase_expansion (hc : c ≠ 0) (t : ℝ) (hd : |launchRate s c| ≤ (n:ℝ)^5) :
    |phaseSignal s c n t -
      launchRate s c * (averageCos n (phaseLag s c t) - exp t) / (2*cosh t^2)| ≤
        4 * launchRate s c ^ 2 / (n:ℝ)^5 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl; norm_num at hd; exact launchRate_ne s hc hd)
  have hp : ((wedge n).card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (wedge_nonempty hn)).ne'
  have h := average_abs (f:=fun i =>
      siteFreq i * (v (gain s c i) t).im -
      launchRate s c * (cos (phaseLag s c t * siteFreq i) - exp t) / (2*cosh t^2))
    hn fun i hi => phase_point hc t hd hi
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_sub] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [phaseSignal,averageCos]
  field_simp

#print axioms phase_point
#print axioms phase_expansion

end ADM.Quantum.Osgood.Pair
