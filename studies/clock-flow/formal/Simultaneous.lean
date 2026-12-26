import ClockFlow.Multiple

/-! Lift the improvement from a normalized polynomial to the
probability of a physical record beyond every selected cut. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ}

def rate (q : ℝ) (s : Finset ℕ) (i : ℕ) :=
  (1+bonus q s)*2*(q^i)^2/(1+(q^i)^2)

theorem scaling (q : ℝ) (m : ℕ) (s : Finset ℕ) (c : ℝ) (p : ℝ → ℝ) :
    law q m s ((c • p)^2) = c^2*law q m s (p^2) := by
  have u : (c • p)^2 = c^2 • (p^2) := by ext; simp [mul_pow]
  rw [law,law,u,mul_smul_comm,map_smul,smul_eq_mul]

namespace Sample
variable (D : Sample q m s)
include D

theorem rate_pos (i : ℕ) : 0 < rate q s i := by
  have v := D.gap
  have z := D.pos
  unfold rate bonus
  positivity

theorem lower (a : i ∈ s) (h : 2*q^(m+1) < 1-q) {P : ℝ → ℝ} (u : P ∈ poly i) :
    rate q s i * P (pole q)^2 ≤ law q m s (P^2) := by
  have p := D.pos
  by_cases z : P (pole q) = 0
  · rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,law,← map_zero (expect q m)]
    apply monotone p D.small h
    intro x hx
    exact mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (D.regular ⟨i,a⟩ hx)) (sq_nonneg (P x))
  let c := wave i (pole q)/P (pole q)
  have g := D.gain_factor a h ((poly i).smul_mem c u)
    (by rw [Pi.smul_apply,smul_eq_mul]; exact div_mul_cancel₀ _ z)
  rw [scaling] at g
  have w : c = (q^i+(q^i)⁻¹)/2 / P (pole q) := by unfold c; rw [pole,exterior p]
  rw [w,mul_comm 2 i,pow_mul] at g
  rw [rate]
  field_simp at g ⊢
  rw [le_div_iff₀ (sq_pos_of_ne_zero z)] at g
  apply le_of_mul_le_mul_left _ (show 0 < 1+(q^i)^2 by positivity)
  linarith only [g]

theorem distance (a : i ∈ s) (h : 2*q^(m+1) < 1-q) (C : ℝ) (r : 0 < C)
    {P : ℝ → ℝ} (u : P ∈ poly i) :
    C*rate q s i/(1+C*rate q s i) ≤ (1-P (pole q))^2+C*law q m s (P^2) := by
  have b := D.rate_pos i
  rw [div_le_iff₀ (by positivity)]
  have d := mul_le_mul_of_nonneg_left (D.lower a h u)
    (show 0 ≤ C*(1+C*rate q s i) by positivity)
  linarith only [d,sq_nonneg (1-(1+C*rate q s i)*P (pole q))]

end Sample
end ClockFlow.Quadrature
