import Formal.ClockWindowCertBinomial

/-!
The integer conversion matrix multiplies the polynomial by n!.
Strictly positive output coefficients imply positivity throughout
the closed cell, including t = 0 and t = 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

theorem convert_exact (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    bern n (convertPower n a) t = n.factorial * ∑ k ∈ range (n+1), a k * t^k := by
  unfold bern convertPower
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k g
  have d : k ≤ n := Nat.le_of_lt_succ (mem_range.mp g)
  have e : (n.choose k : ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial d
  simp_rw [← mul_assoc,← sum_mul]
  rw [binomial d,basis,show t+(1-t)=1 by ring,one_pow]
  linear_combination t^k * a k * e

theorem bern_pos {n : ℕ} {a : ℕ → ℝ} (b : ∀ i ≤ n, 0 < a i)
    {t : ℝ} (h : t ∈ Set.Icc 0 1) : 0 < bern n a t := by
  have j := h.1
  have v := sub_nonneg.mpr h.2
  unfold bern
  refine sum_pos' ?_ ?_
  · intro i g
    have p := b i (Nat.le_of_lt_succ (mem_range.mp g))
    unfold basis
    positivity
  rcases j.eq_or_lt with r|r
  · refine ⟨0,by simp,?_⟩
    rw [← r]
    simpa [basis] using b 0 (Nat.zero_le _)
  refine ⟨n,by simp,?_⟩
  simpa [basis] using mul_pos (pow_pos r n) (b n le_rfl)

theorem power_pos {n : ℕ} {a : ℕ → ℝ} (b : ∀ i ≤ n, 0 < convertPower n a i)
    {t : ℝ} (h : t ∈ Set.Icc 0 1) : 0 < ∑ k ∈ range (n+1), a k * t^k := by
  have u := bern_pos b h
  rw [convert_exact] at u
  exact pos_of_mul_pos_right u (by positivity)

end ClockNetwork.WindowCert
