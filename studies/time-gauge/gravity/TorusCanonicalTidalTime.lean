import TorusCanonicalInstall
import SliceWeylModePacket

/-! Relating the clock of free propagation to the geometric de Sitter clock. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}

/-- Proper FRW time from the unit scale. The log chart starts at scale exp s. -/
def proper (s c t : ℝ) : ℝ := (s + t) / hubble c

theorem rate_ne (hc : c ≠ 0) : hubble c ≠ 0 := by
  unfold hubble
  exact div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)

theorem size_eq (s t : ℝ) (hc : c ≠ 0) :
    size c (proper s c t) = exp (s+t) := by
  rw [size,proper,mul_div_cancel₀ _ (rate_ne hc)]

theorem eta_eq (s t : ℝ) (hc : c ≠ 0) :
    DeSitter.eta c (proper s c t) = -1 / (hubble c * exp (s+t)) := by
  rw [DeSitter.eta,if_neg (rate_ne hc),size_eq _ _ hc]

theorem elapsed_eq (s t : ℝ) (hc : c ≠ 0) :
    elapsed s c t = DeSitter.eta c (proper s c t) - DeSitter.eta c (proper s c 0) := by
  rw [elapsed,eta_eq _ _ hc,eta_eq _ _ hc,add_zero,Real.exp_add,
    Real.exp_neg,Real.exp_neg,hubble]
  field_simp
  ring

theorem angle_eq (s t : ℝ) (hc : c ≠ 0) (i : Site) :
    wave s c t i = siteFreq i * (DeSitter.eta c (proper s c t) -
      DeSitter.eta c (proper s c 0)) := by
  rw [wave_eq,elapsed_eq _ _ hc]

theorem elapsed_one (t : ℝ) (hc : c ≠ 0) :
    elapsed 0 c t = DeSitter.eta c (t / hubble c) + 1/hubble c := by
  rw [elapsed_eq _ _ hc,eta_eq 0 0 hc,zero_add,Real.exp_zero,mul_one,
    proper,zero_add,neg_div,sub_neg_eq_add]

theorem inverse_gain (s : ℝ) (hc : c ≠ 0) (i : Site) :
    1 / gain s c i = hubble c * exp s / siteFreq i := by
  have hω := siteFreq_pos i
  rw [gain,Real.exp_neg,hubble]
  field_simp

#print axioms elapsed_eq
#print axioms inverse_gain
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
