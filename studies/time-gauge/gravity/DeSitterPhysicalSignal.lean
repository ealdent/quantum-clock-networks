import DeSitterPhysicalDetector

/-! # Clock signal from fixed, bounded, translation-invariant tests -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Binary

variable (e : Catalog) (c t : ℝ) (i : ℕ)

/-- The local compressed statistics reproduce one oscillator even though the
full Hilbert space and the measurement constraint are different. -/
theorem coefficient (q p : ℝ) :
    ⟪(state e c t).val,Physical.Local i ⟨q,p,0,0⟩ (state e c t).val⟫_ℂ =
      ⟪vacuum enumeration c t,Fock.Local (single e i) q p (vacuum enumeration c t)⟫_ℂ := by
  rw [state_val,← (prepare e c t).symm.inner_map_map,inverse_covariant,
    LinearIsometryEquiv.symm_apply_apply,vacuum_weyl]
  have h (M : Step) : Weyl.Label.transfer M ⟨q,p,0,0⟩ = ⟨M.top q p,M.bot q p,0,0⟩ := by
    simp [Weyl.Label.transfer,Step.top,Step.bot]
  rw [h,Endpoints.local_coefficient]
  rfl

theorem clock_covariance (hc : c ≠ 0) (s A B : ℝ) :
    prob (probe e i (displacement c (k e i) t B) (modulation c (k e i) t A B))
      (evolution e c s t (state e c s)) = (1 + Real.exp (-(moment c (k e i) t A B)/2))/2 := by
  have h := DeSitter.vacuum_test enumeration c t (single e i) A B
  unfold DeSitter.test at h
  rw [single_freq] at h
  rw [transports,probe_rule e _ _ _ (unit e c t),coefficient,h,Complex.ofReal_re,
    moment_value hc (k_pos e i)]

def signal (x : fixed e) (i : ℕ) (q p : ℝ) := 2 * prob (probe e i q p) x - 1

theorem signal_eq (q p : ℝ) :
    signal e (state e c t) i q p =
      DeSitter.signal (vacuum enumeration c t) (single e i) q p := by
  rw [signal,probe_rule e _ _ _ (unit e c t),coefficient,DeSitter.signal]
  ring

theorem signal_pos (q p : ℝ) : 0 < signal e (state e c t) i q p := by
  rw [signal_eq,DeSitter.signal_eq]
  exact Real.exp_pos _

def contrast (x : fixed e) (i : ℕ) :=
  (k e i)^3 * (Real.log (signal e x i 1 1) - Real.log (signal e x i 1 (-1)))

theorem contrast_eq : contrast e (state e c t) i = rate c t ^ 3 := by
  rw [contrast,signal_eq,signal_eq,odd_probe,single_freq,← mul_pow,u,
    mul_div_cancel₀ _ (k_pos e i).ne',rate]

def probeRate (x : fixed e) (i : ℕ) :=
  k e i * (Real.log (signal e x i 1 1) - Real.log (signal e x i 1 (-1))) /
    (-4 * Real.log (signal e x i 0 1) - 1)

theorem signed_rate : probeRate e (state e c t) i = rate c t := by
  rw [probeRate,signal_eq,signal_eq,signal_eq,← single_freq e i]
  exact DeSitter.signed_rate _ _ _ _

def probeTime (c : ℝ) (x : fixed e) (i : ℕ) :=
  Real.log (probeRate e x i / hubble c) / hubble c

theorem time_from_probe (hc : c ≠ 0) : probeTime e c (state e c t) i = t := by
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  rw [probeTime,signed_rate,rate,mul_div_cancel_left₀ _ h,size,Real.log_exp,
    mul_div_cancel_left₀ _ h]

theorem phase_rate {d s : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : state e d s = z • state e c t) : rate d s = rate c t := by
  rw [← signed_rate e d s 0,← signed_rate e c t 0,h]
  simp only [probeRate,signal,phase_prob _ hz]

#print axioms coefficient
#print axioms clock_covariance
#print axioms contrast_eq
#print axioms signed_rate
#print axioms time_from_probe
#print axioms phase_rate

end ADM.Quantum.HJ.Flow.DeSitter.Torus
