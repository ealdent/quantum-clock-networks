import GowdyPhaseLimit
import GowdyIdentification

/-! # Removing phase aliasing without a prior on either endpoint -/
noncomputable section
namespace ADM.Gowdy.Endpoints
open UV Filter
open scoped Topology
set_option maxHeartbeats 1050000

variable {s t r u : ℝ}

theorem rotor_step (s t : ℝ) (n : ℕ) :
    rotor (freq (n+1)) s t = rotor (freq n) s t * rotor (freq 0) s t := by
  unfold rotor freq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_ne (hs : 0 < s) (ht : 0 < t) (n : ℕ) : wave (freq n) s t ≠ 0 := by
  have h : 0 < ‖wave (freq n) s t‖^2 := by
    rw [wave,norm_mul,rotor_norm,one_mul,q_norm]
    exact position_pos (freq_pos n) hs ht
  exact fun e => by simp [e] at h

theorem wave_unique (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (he : ∀ n, q (freq n) s t ^ 2 = q (freq n) r u ^ 2) :
    ∀ n, wave (freq n) s t ^ 2 = wave (freq n) r u ^ 2 := by
  let z := fun n => rotor (freq n) s t ^ 2 / rotor (freq n) r u ^ 2
  have hc (n : ℕ) : z (n+1) = z n * z 0 := by
    simp only [z,rotor_step,mul_pow,mul_div_mul_comm]
  have hz (n : ℕ) : wave (freq n) s t^2 = z n * wave (freq n) r u^2 := by
    have h := pow_ne_zero 2 (Complex.exp_ne_zero (((freq n*(u-r):ℝ):ℂ)*Complex.I))
    change rotor (freq n) r u ^ 2 ≠ 0 at h
    rw [wave,wave,mul_pow,mul_pow,he]
    dsimp only [z]
    rw [← mul_assoc,div_mul_cancel₀ _ h]
  have hv : Tendsto z atTop (𝓝 1) := by
    have h := ((wave_limit hs ht).pow 2).div ((wave_limit hr hu).pow 2) (by norm_num)
    rw [one_pow,div_one] at h
    exact h.congr fun n => by rw [Pi.div_apply,hz,mul_div_cancel_right₀ _ (pow_ne_zero 2 (wave_ne hr hu n))]
  have h₀ : z 0 = 1 := by
    have h := hv.mul_const (z 0)
    rw [one_mul] at h
    exact tendsto_nhds_unique (h.congr (fun n => (hc n).symm)) (hv.comp (tendsto_add_atTop_nat 1))
  have ho (n : ℕ) : z n = 1 := by
    induction n with
    | zero => exact h₀
    | succ n ih => rw [hc,ih,h₀,one_mul]
  exact fun n => by rw [hz,ho,one_mul]

theorem delay_unique (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (he : ∀ n, q (freq n) s t ^ 2 = q (freq n) r u ^ 2) :
    delay s t = delay r u := by
  have h := square_limit hs ht
  simp_rw [wave_unique hs ht hr hu he] at h
  have e := tendsto_nhds_unique h (square_limit hr hu)
  exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (mul_right_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e))

theorem offset_unique (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (he : ∀ n, q (freq n) s t ^ 2 = q (freq n) r u ^ 2) :
    Signal.A s - Signal.A t = Signal.A r - Signal.A u := by
  have h (n : ℕ) : Signal.P (freq n) s t = Signal.P (freq n) r u := by
    simpa only [norm_pow,q_norm,Signal.P] using congrArg norm (he n)
  rw [← Signal.signal_limsup hs ht,← Signal.signal_limsup hr hu]
  have hh : Signal.signal s t = Signal.signal r u := by
    funext n; rw [Signal.signal,Signal.signal,h]
  rw [hh]

#print axioms wave_unique
#print axioms delay_unique
#print axioms offset_unique
end ADM.Gowdy.Endpoints
