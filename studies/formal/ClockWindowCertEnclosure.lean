import Formal.ClockWindowCertTaylor

/-!
Uniform error on one cell, including coefficient error and the
analytic tail. The polynomial degree is a parameter, instantiated
at 36 for the physical window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

theorem eval_error {a b : ℕ → ℝ} {n : ℕ} (v : t ∈ Set.Icc 0 1)
    (d : ∀ i ≤ n, |a i-b i| ≤ u) : |eval n a t-eval n b t| ≤ (n+1:ℝ)*u := by
  rw [eval,eval,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (n+1), u := by
      apply sum_le_sum
      intro i j
      rw [← sub_mul,abs_mul,abs_pow,abs_of_nonneg v.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ v.1 v.2)).trans
        (d i (Nat.le_of_lt_succ (mem_range.mp j)))
    _ = _ := by simp

def loss (n : ℕ) (u ε : ℝ) :=
  (n+1:ℝ)*(u*81+2*((5*81+1)*ε))+remainder n

theorem enclosure {n : ℕ} (d : 6 ≤ n) (v : s ∈ Set.Icc 0 1)
    (p : |x| ≤ 4) (q : |y| ≤ 4) (m : ∀ i ≤ n, (4:ℝ)^i ≤ 81*i.factorial)
    (h : |x-y| ≤ 5*ε) (r : ‖cis t - z‖ ≤ u) (g : u ≤ 1)
    (f : ℕ → ℝ) (w : ∀ k ≤ n, |coeff k y-f k| ≤ ε) :
    |Real.cos (t+x*s) - eval n (fun k => signedPart z k * f k) s| ≤ loss n u ε := by
  have a (k : ℕ) (j : k ≤ n) := signed_error (k:=k) p q (fun i b => m i (b.trans j)) h (w k j) r g
  rw [loss,add_comm _ (remainder n)]
  exact (abs_sub_le _ (eval n (series t x) s) _).trans
    (add_le_add (taylor n d t p v) (eval_error (n:=n) (a:=series t x) (b:=fun k => signedPart z k * f k) v a))

set_option maxRecDepth 4096 in
theorem small_table (i : ℕ) (k : i ≤ 36) : (4:ℝ)^i ≤ 81*i.factorial := by
  have q : ∀ j ∈ range 37, (4:ℕ)^j ≤ 81*j.factorial := by decide
  exact_mod_cast q i (mem_range.mpr (by omega))

end ClockNetwork.WindowCert
