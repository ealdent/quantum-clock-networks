import Formal.ClockWindowCertSystem

/-!
A common binomial identity gives both the exact power-to-Bernstein
matrix and half-cell restriction. The sums include both endpoints.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

def basis (n i : ℕ) (x y : ℝ) := (n.choose i:ℝ) * x^i * y^(n-i)

theorem binomial {k n : ℕ} (h : k ≤ n) (x y : ℝ) :
    ∑ i ∈ range (n+1), basis n i x y * (i.choose k : ℝ) =
      basis n k x (x+y) := by
  let a (i : ℕ) := basis n i x y * (i.choose k : ℝ)
  have j : ∑ i ∈ range k, a i = 0 := by
    apply sum_eq_zero
    intro i g
    simp [a,Nat.choose_eq_zero_of_lt (mem_range.mp g)]
  calc
    _ = ∑ i ∈ range (n-k+1), a (k+i) := by
      have f := sum_range_add a k (n-k+1)
      rw [show k+(n-k+1)=n+1 by omega,j,zero_add] at f
      exact f
    _ = _ := by
      unfold basis
      rw [add_pow,mul_sum]
      apply sum_congr rfl
      intro i u
      have g := mem_range.mp u
      have m : (n.choose (k+i):ℝ) * ((k+i).choose k:ℝ) =
          (n.choose k:ℝ) * ((n-k).choose i : ℝ) := by
        exact_mod_cast (show n.choose (k+i)*(k+i).choose k =
            n.choose k*(n-k).choose i by
          rw [Nat.choose_mul (by omega) (by omega),Nat.add_sub_cancel_left])
      unfold a basis
      rw [pow_add,show n-(k+i)=n-k-i by omega]
      linear_combination x^k * x^i * y^(n-k-i) * m

def bern (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range (n+1), basis n i t (1-t) * a i

def convertPower (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ k ∈ range (n+1), (i.choose k:ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) * a k

end ClockNetwork.WindowCert
