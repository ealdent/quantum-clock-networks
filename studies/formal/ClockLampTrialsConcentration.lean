import Formal.ClockLampTrialsEnvelope

/-!
For any continuation with correct-answer probability
at least c whenever the input difference is within δ,
subtract the two one-sided tail bounds.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {p q δ : ℝ} {n : ℕ} {u v : ℝ → ℝ}
variable (h : p ∈ Set.Icc (0:ℝ) 1) (k : q ∈ Set.Icc (0:ℝ) 1)

theorem outside (e : 0 < δ) (b : 0 < n) {z : ℝ} (l : δ < |z/n-(p-q)|) :
    1 ≤ envelope n p q δ (2*δ) z + envelope n p q δ (-2*δ) z := by
  have j : 0 < (n:ℝ) := by exact_mod_cast b
  have f (r : ℝ) : 0 < envelope n p q δ r z := exp_pos _
  rcases lt_abs.mp l with m | m
  · have v := (lt_div_iff₀ j).mp (show δ+(p-q) < z/n by linarith)
    apply le_add_of_le_of_nonneg _ (f _).le
    apply Real.one_le_exp_iff.mpr
    linarith [mul_lt_mul_of_pos_left v e]
  have v := (div_lt_iff₀ j).mp (show z/n < p-q-δ by linarith)
  apply le_add_of_nonneg_of_le (f _).le
  apply Real.one_le_exp_iff.mpr
  linarith [mul_lt_mul_of_pos_left v e]

include h k in
theorem concentration (e : 0 < δ) (b : 0 < n) {c : ℝ} (d : c ≤ 1)
    (f : ∀ z, 0 ≤ u z) (g : ∀ z, |z/n-(p-q)| ≤ δ → c ≤ u z) :
    c - 2*exp (-(n:ℝ)*δ^2) ≤ average p q u n 0 := by
  let U := envelope n p q δ (2*δ)
  let V := envelope n p q δ (-2*δ)
  have r (z : ℝ) : c - U z - V z ≤ u z := by
    rcases le_or_gt |z/n-(p-q)| δ with m | m
    · have t : 0 < U z := exp_pos _
      have s : 0 < V z := exp_pos _
      linarith only [g z m,t,s]
    have j : 1 ≤ U z + V z := outside e b m
    linarith only [j,d,f z]
  have m := ordered h k r n 0
  rw [subtract] at m
  have s : average p q U n 0 ≤ exp (-(n:ℝ)*δ^2) :=
    envelope_bound h k (by ring) n
  have t : average p q V n 0 ≤ exp (-(n:ℝ)*δ^2) :=
    envelope_bound h k (by ring) n
  linarith only [m,s,t]

end ClockNetwork.LampTrials
