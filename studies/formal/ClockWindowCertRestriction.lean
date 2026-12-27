import Formal.ClockWindowCertMidpoint

/-!
Both integer child lists represent exact restrictions of the
parent polynomial up to the same positive factor of 2^n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

theorem factor {i n : ℕ} (g : i ≤ n) (t : ℝ) :
    basis n i t (1-t) * 2^(n-i) = 2^n * basis n i (t/2) (1-t) := by
  have h : (2:ℝ)^n = 2^i * 2^(n-i) := by rw [← pow_add,Nat.add_sub_of_le g]
  unfold basis
  rw [h,div_pow]
  field_simp

theorem first_value (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    bern n (firstHalf n a) t = 2^n * bern n a (t/2) := by
  calc
    _ = ∑ i ∈ range (n+1), ∑ k ∈ range (n+1),
        basis n i (t/2) (1-t) * (i.choose k:ℝ) * (2^n * a k) := by
      apply sum_congr rfl
      intro i d
      have j := Nat.le_of_lt_succ (mem_range.mp d)
      rw [firstHalf,← mul_assoc,factor j,extend j,mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm,bern,mul_sum]
      apply sum_congr rfl
      intro k d
      rw [← sum_mul,binomial (Nat.le_of_lt_succ (mem_range.mp d)),
        show t/2+(1-t)=1-t/2 by ring]
      ring

theorem second_value (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    bern n (secondHalf n a) t = 2^n * bern n a ((1+t)/2) := by
  rw [secondHalf,reverse_value,first_value,reverse_value]
  ring_nf

theorem cascade_reflect (n : ℕ) (a : ℕ → ℝ) (m j : ℕ) (h : j+m ≤ n) :
    cascade (reverse n a) m j = cascade a m (n-(j+m)) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [cascade,cascade,ih j (by omega),ih (j+1) (by omega),add_comm]
    rw [show n-(j+1+m)=n-(j+(m+1)) by omega,
      show n-(j+m)=n-(j+(m+1))+1 by omega]

end ClockNetwork.WindowCert
