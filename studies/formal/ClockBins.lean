import Formal.ClockDensity

/-!
Joint measurement with finite resolution. Positive displacement bins
include all starting sites, all absolute readings and any compatible
unbound contribution. Keep their full success probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} [Fintype B] (z : ℂ) (h : Complex.normSq z = 1)
variable (f : Policy (graph n) B)

def bin (S : Finset ℕ) (a b : ℕ) := ∑ d ∈ S, lag d a b
def binMass (n : ℕ) (S : Finset ℕ) := ∑ d ∈ S, mass n d

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem indicator (S : Finset ℕ) (a b : ℕ) :
    bin S a b = if b ≤ a ∧ a-b ∈ S then 1 else 0 := by
  have p (d : ℕ) : a = b+d ↔ d = a-b ∧ b ≤ a := by omega
  simp only [bin,lag,p,ite_and]
  rw [sum_ite_eq']
  split_ifs <;> simp_all

theorem bin_prob (S : Finset ℕ) : chance (pulseState z h f) (bin S) = binMass n S := by
  have a := lag_mass (phase z h) (phase z h) f twins twins_unit
  simp only [binMass,← a,chance,expectation,pulseState,bin,mul_sum]
  rw [sum_comm]

theorem bin_fringe (S : Finset ℕ) : fringe (pulseState z h f) (bin S) =
    ∑ d ∈ S, (mass n d:ℂ)*z^d := by
  simp only [← fringe_at z h f,fringe,reduce,bin,Complex.ofReal_sum,sum_mul,← mul_sum]
  rw [sum_comm]

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
section

theorem mass_nn (n d : ℕ) : 0 ≤ mass n d := by
  exact div_nonneg (add_nonneg (by split <;> norm_num) (Nat.cast_nonneg _)) (multiplicity_pos n).le

theorem bin_lower {i j : ℕ} (a : i ≤ j) (b : j ≤ n) (c : 2 ≤ n) :
    ((j:ℝ)-i) * ((n:ℝ)-j) ≤ (n:ℝ)^2 * binMass n (Ico i j) := by
  have e (d : ℕ) (m : d ∈ Ico i j) : (n:ℝ)-j ≤ (n:ℝ)^2 * mass n d := by
    have t : n-j ≤ 2*((n-d)/2) := by have := mem_Ico.mp m; omega
    have x : (n:ℝ)-j ≤ 2*((↑((n-d)/2)):ℝ) := by rw [← Nat.cast_sub b]; exact_mod_cast t
    have y : 2*Circle.multiplicity n ≤ (n:ℝ)^2 := by
      have k := choose_two n
      have p : 2 ≤ (n:ℝ) := by exact_mod_cast c
      unfold Circle.multiplicity; nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right y (mass_nn n d))
    rw [mul_assoc,mass,mul_div_cancel₀ _ (multiplicity_pos n).ne']
    split <;> linarith
  have d := sum_le_sum e
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub a,← mul_sum] at d
  exact d
end

end ClockNetwork.Hands
