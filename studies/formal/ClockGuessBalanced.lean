import Formal.ClockGuessOptimum

/-!
The same measurement on both rings attains the synchronization
optimum for equal weights. It does so without sacrificing either
mode. The three-site alternative gives a smaller, nonzero signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (p : ℝ) (P Q : Dial n q)

theorem from_diagonal (r : ℝ)
    (h : ∀ t, Q.outcome t (givenAt p P t) = (r:ℂ)) :
    success p P Q = r := by
  have a (t : ZMod n) : (n:ℝ)*(Q.outcome t (unscaled p P t)).re = r := by
    have k := h t
    rw [scaled_outcome] at k
    simpa [Complex.mul_re] using congrArg Complex.re k
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)
  rw [success,mul_sum]
  simp only [a,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

variable (e : (n:ZMod q) ≠ 0)
include e

theorem paired_state : givenAt p (reader e) = decoded p q :=
  funext fun t => funext fun x => funext fun y => decoded_states p t e x y

theorem paired_score : success p (reader e) (reader e) = (1+1/2)/(n:ℝ) := by
  apply from_diagonal
  intro t
  rw [paired_state,shared_read,commonLaw,sub_self,phase_zero,Complex.one_re]

theorem paired_member : success p (reader e) (reader e) ∈ synchronizations p n q := by
  refine ⟨reader e,reader e,?_,?_,rfl⟩ <;> rw [paired_state]
  · exact recovered p e
  exact all_readings e p

theorem paired_optimal : IsGreatest (synchronizations (1/2) n q)
    (success (1/2) (reader e) (reader e)) := by
  rw [paired_score]
  convert best_guess (1/2) e (by norm_num) (by norm_num) using 1
  norm_num

theorem nearby_state : givenAt p (nearbyMeter n q) = nearbyRead p q :=
  funext fun t => funext fun x => funext fun y => local_readout p t e x y

theorem nearby_score :
    success p (nearbyMeter n q) (nearbyMeter n q) = (1+fractionSeen n^2)/n := by
  apply from_diagonal
  intro t
  rw [nearby_state p e,local_law p t t e,nearLaw,sub_self,phase_zero,Complex.one_re,mul_one]

theorem nearby_member : success p (nearbyMeter n q) (nearbyMeter n q) ∈
    synchronizations p n q := by
  refine ⟨nearbyMeter n q,nearbyMeter n q,?_,?_,rfl⟩ <;> rw [nearby_state p e]
  · exact (nearby_clock p e).1
  exact (nearby_clock p e).2

end ClockNetwork.Resonance
