import Formal.ClockOnsetRatio

/-!
Control the next conditional difference with a bound on the
number of frequencies in each joint probability. The conditioning
event at the prediction point enters explicitly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {Λ Δ : Finset ℝ} {p q r s : ℝ → ℝ}

theorem mass_bound {t : ℝ} (u : r t ∈ Set.Ioc (0:ℝ) 1) (v : s t ∈ Set.Ioc (0:ℝ) 1)
    {ε : ℝ} (e : |p t / r t - q t / s t| ≤ ε) :
    |p t * s t - r t * q t| ≤ ε := by
  rw [cross_identity u.1.ne' v.1.ne',abs_of_pos u.1,abs_of_pos v.1]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) u.1.le) v.2).trans
    ((mul_le_of_le_one_right (abs_nonneg _) u.2).trans e)

theorem conditional_prediction (a : Limited Λ p) (b : Limited Λ r)
    (c : Limited Δ q) (d : Limited Δ s) {k : ℕ} (j : Λ.card * Δ.card ≤ k)
    (T h : ℝ) {ε : ℝ} (e : 0 ≤ ε)
    (past : ∀ m < k, let t := point T h m
      r t ∈ Set.Ioc (0:ℝ) 1 ∧ s t ∈ Set.Ioc (0:ℝ) 1 ∧ |p t / r t - q t / s t| ≤ ε)
    (u : 0 < r (point T h k)) (v : 0 < s (point T h k)) :
    let t := point T h k
    |p t / r t - q t / s t| ≤ (2^k-1)*ε / (r t*s t) := by
  have z := (cross a b c d).prediction ((size Λ Δ).trans j) T h e
    (fun m w => mass_bound (past m w).1 (past m w).2.1 (past m w).2.2)
  rw [cross_identity u.ne' v.ne',abs_of_pos u,abs_of_pos v,mul_assoc] at z
  exact (le_div_iff₀ (mul_pos u v)).mpr z

end ClockNetwork.Onset
