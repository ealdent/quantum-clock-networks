import Formal.ClockLampTrialsHoeffding

/-!
Expected payoff after n independent pairs of shots
with respective light probabilities p and q. The state
variable z counts the net excess of lights.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {p q δ : ℝ} {n : ℕ} {u v : ℝ → ℝ}
variable (h : p ∈ Set.Icc (0:ℝ) 1) (k : q ∈ Set.Icc (0:ℝ) 1)

def average (p q : ℝ) (u : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => u z
  | n+1, z =>
    p*(q * average p q u n z + (1-q) * average p q u n (z+1)) +
    (1-p)*(q * average p q u n (z-1) + (1-q) * average p q u n z)

theorem subtract (p q c : ℝ) (u v : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    average p q (fun x => c - u x - v x) n z =
      c - average p q u n z - average p q v n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [average,ih]
    ring

include h k in
theorem ordered (g : ∀ t, u t ≤ v t) (n : ℕ) (z : ℝ) :
    average p q u n z ≤ average p q v n z := by
  induction n generalizing z with
  | zero => exact g z
  | succ n ih =>
    rw [average,average]
    have j (x y : ℝ) := add_le_add (mul_le_mul_of_nonneg_left (ih x) k.1)
      (mul_le_mul_of_nonneg_left (ih y) (sub_nonneg.mpr k.2))
    exact add_le_add (mul_le_mul_of_nonneg_left (j _ _) h.1)
      (mul_le_mul_of_nonneg_left (j _ _) (sub_nonneg.mpr h.2))

theorem exponential (p q r b : ℝ) (n : ℕ) (z : ℝ) :
    average p q (fun x => exp (r*x+b)) n z =
      exp (r*z+b)*(moment p r * moment q (-r))^n := by
  induction n generalizing z with
  | zero => simp [average]
  | succ n ih =>
    rw [average,ih,ih,ih,pow_succ]
    rw [show r*(z+1)+b = (r*z+b)+r by ring,
      show r*(z-1)+b = (r*z+b)+(-r) by ring,exp_add (r*z+b),exp_add (r*z+b)]
    have g : exp r * exp (-r) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    generalize (moment p r * moment q (-r))^n = M
    unfold moment
    linear_combination -(p*q*exp (r*z+b)*M)*g

end ClockNetwork.LampTrials
