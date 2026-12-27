import Formal.ClockTrialsProtocol

/-!
Apply the one-coin moment bound to a sum of independent
binary answers. The second entry of the difference routine
is identically zero and costs no calls.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
open Real LampTrials
variable {p : ℝ} {n : ℕ}

def majorant (n : ℕ) (p δ r z : ℝ) := exp (r*z - n*(p*r+4*δ^2))

theorem estimate {r : ℝ} (a : p ∈ Set.Icc (0:ℝ) 1) (w : r^2 = 16*ε^2) (n : ℕ) :
    average p 0 (majorant n p ε r) n 0 ≤ exp (-2*n*ε^2) := by
  let b := -(n*(p*r+4*ε^2))
  change average p 0 (fun z => exp (r*z+b)) n 0 ≤ _
  rw [exponential,mul_zero,zero_add,show LampTrials.moment 0 (-r) = 1 by
    simp [LampTrials.moment],mul_one]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (LampTrials.pos a _).le
    (LampTrials.raw a _) n) (exp_pos _).le).trans_eq
  rw [← exp_nat_mul,← exp_add,w]
  unfold b
  congr 1
  ring

theorem tail (d : 0 < ε) (b : 0 < n) {z : ℝ} (l : ε < |z/n-p|) :
    1 ≤ majorant n p ε (4*ε) z + majorant n p ε (-4*ε) z := by
  have j : 0 < (n:ℝ) := by exact_mod_cast b
  have f (r : ℝ) : 0 < majorant n p ε r z := exp_pos _
  rcases lt_abs.mp l with m | m
  · have v := (lt_div_iff₀ j).mp (show ε+p < z/n by linarith)
    apply le_add_of_le_of_nonneg _ (f _).le
    apply Real.one_le_exp_iff.mpr
    linarith [mul_lt_mul_of_pos_left v d]
  have v := (div_lt_iff₀ j).mp (show z/n < p-ε by linarith)
  apply le_add_of_nonneg_of_le (f _).le
  apply Real.one_le_exp_iff.mpr
  linarith [mul_lt_mul_of_pos_left v d]

theorem concentration (a : p ∈ Set.Icc (0:ℝ) 1) (d : 0 < ε) (b : 0 < n)
    {c : ℝ} (l : c ≤ 1) {u : ℝ → ℝ} (g : ∀ z, 0 ≤ u z)
    (k : ∀ z, |z/n-p| ≤ ε → c ≤ u z) :
    c - 2*exp (-2*n*ε^2) ≤ average p 0 u n 0 := by
  let U := majorant n p ε (4*ε)
  let V := majorant n p ε (-4*ε)
  have r (z : ℝ) : c - U z - V z ≤ u z := by
    rcases le_or_gt |z/n-p| ε with m | m
    · have t : 0 < U z := exp_pos _
      have s : 0 < V z := exp_pos _
      linarith only [k z m,t,s]
    have j : 1 ≤ U z + V z := tail d b m
    linarith only [j,l,g z]
  have m := LampTrials.ordered a (show (0:ℝ) ∈ Set.Icc 0 1 by simp) r n 0
  rw [LampTrials.subtract] at m
  have s : average p 0 U n 0 ≤ exp (-2*n*ε^2) := estimate a (by ring) n
  have t : average p 0 V n 0 ≤ exp (-2*n*ε^2) := estimate a (by ring) n
  linarith only [m,s,t]

end ClockNetwork.ClockTrials
