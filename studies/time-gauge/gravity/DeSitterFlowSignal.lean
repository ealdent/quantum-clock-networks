import DeSitterFlowReadout

/-! # A fixed bounded probe of the comoving oscillator

The probe parameters never involve the unknown time. Three local Weyl
expectations recover the signed rate H a. A calibrated H then recovers
the volume time. These are state expectations, not single-shot data. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open ADM.Gowdy
open scoped InnerProductSpace

def rate (c t : ℝ) := hubble c * size c t

def signal (ψ : Sector) (i : ℕ) (q p : ℝ) :=
  (⟪ψ,Fock.Local i q p ψ⟫_ℂ).re

def probeRate (k : ℝ) (ψ : Sector) (i : ℕ) :=
  k * (Real.log (signal ψ i 1 1) - Real.log (signal ψ i 1 (-1))) /
    (-4 * Real.log (signal ψ i 0 1) - 1)

def probeTime (c k : ℝ) (ψ : Sector) (i : ℕ) :=
  Real.log (probeRate k ψ i / hubble c) / hubble c

variable (e : Enumeration) (c t : ℝ) (i : ℕ)

theorem signal_eq (q p : ℝ) :
    let b := u c (waveNumber e i) t
    signal (vacuum e c t) i q p =
      Real.exp (-(((1-b^2)*q + b*p)^2 + (-b*q+p)^2)/4) := by
  dsimp only
  rw [signal,vacuum_weyl,Complex.ofReal_re,column,frame,comp_adj,rot_adjoint,
    comp_top,comp_bot,rot_norm]
  simp [shear,Step.adj,Step.top,Step.bot]

theorem second_probe :
    -4 * Real.log (signal (vacuum e c t) i 0 1) - 1 = u c (waveNumber e i) t ^ 2 := by
  rw [signal_eq,Real.log_exp]
  ring

theorem odd_probe :
    Real.log (signal (vacuum e c t) i 1 1) -
    Real.log (signal (vacuum e c t) i 1 (-1)) = u c (waveNumber e i) t ^ 3 := by
  rw [signal_eq,signal_eq,Real.log_exp,Real.log_exp]
  ring

theorem signed_rate :
    probeRate (waveNumber e i) (vacuum e c t) i = rate c t := by
  have hp := number_pos e i
  rw [probeRate,odd_probe,second_probe]
  have h (x : ℝ) : waveNumber e i * x^3 / x^2 = waveNumber e i * x := by
    by_cases hx : x = 0
    · rw [hx]
      norm_num
    field_simp
  rw [h,u,rate,mul_div_cancel₀ _ hp.ne']

theorem time_from_probe (hc : c ≠ 0) :
    probeTime c (waveNumber e i) (vacuum e c t) i = t := by
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  rw [probeTime,signed_rate,rate,mul_div_cancel_left₀ _ h,size,Real.log_exp,
    mul_div_cancel_left₀ _ h]

theorem agrees_with_volume (hc : c ≠ 0) (s : ℝ) :
    probeTime c (waveNumber e i) (evolution e c s t (vacuum e c s)) i =
      reading c (slice c t) := by
  rw [carries_vacuum,time_from_probe e c t i hc,reads c t hc]

theorem signal_phase (ψ : Sector) {z : ℂ} (hz : ‖z‖ = 1) (q p : ℝ) :
    signal (z • ψ) i q p = signal ψ i q p := by
  rw [signal,signal,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_mul]

theorem phase_rate {d s : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (he : vacuum e d s = z • vacuum e c t) : rate d s = rate c t := by
  rw [← signed_rate e d s 0,← signed_rate e c t 0,he,probeRate,probeRate]
  simp only [signal_phase _ _ hz]

theorem no_return (hc : c ≠ 0) (s : ℝ) (hs : s ≠ t) :
    ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ vacuum e c s = z • vacuum e c t := by
  rintro ⟨z,hz,he⟩
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  exact rates_separate hc hs (mul_left_cancel₀ h (phase_rate e c t hz he))

#print axioms signal_eq
#print axioms signed_rate
#print axioms time_from_probe
#print axioms agrees_with_volume
#print axioms no_return

end ADM.Quantum.HJ.Flow.DeSitter
