import Formal.ClockLampDeficitClock

/-!
Near-certain bright and dark rows carry a fixed positive
penalty. These coarse constants leave room for measured
values close to the ideal zero-time pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {w m : ℝ} {l u v : ℂ}

theorem near (d : 0 ≤ w) (b : w < 403/1000) (f : 0 < m) (k : m < 401/1000)
    (h : 44/1000 < ‖l‖) (x : 988/1000 ≤ ‖u‖) (y : ‖v‖ ≤ 12/1000) :
    1/600 < penalty w m l u v := by
  have g : Complex.normSq v < Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) (by decide)
  have e : 335/10000 < ‖LampDeficit.residual w m (conj l) v u‖ := by
    unfold LampDeficit.residual
    rw [norm_sub_rev]
    apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
    rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have a := mul_le_mul h.le x (by norm_num) (norm_nonneg _)
    have c := mul_le_mul (add_le_add b.le k.le) y (norm_nonneg _) (by norm_num)
    linarith
  rw [penalty,failed,if_neg (not_le.mpr g),lt_div_iff₀ (by positivity),Complex.normSq_eq_norm_sq]
  have t := mul_le_mul (mul_le_mul_of_nonneg_left k.le (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add b.le k.le) (by positivity) (by norm_num)
  nlinarith only [t,e]

theorem link {α β : ℂ} (o : Setting α β) : 44/1000 < ‖overlapSum first (second α β)‖ := by
  have t := square_value o
  rw [Complex.normSq_eq_norm_sq] at t
  have a := pow_le_pow_left₀ (by norm_num) weight_bounds.1.le 2
  have b := pow_le_pow_left₀ strict.1.le
    (show ceiling ≤ 400222614/10^9 by linarith [LampLimit.bracket.2]) 2
  unfold first second
  nlinarith only [t,a,b,norm_nonneg (overlapSum (amplitudes 1 1) (amplitudes α β))]

end ClockNetwork.LampDeficit
