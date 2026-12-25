import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace OldReader

/-- The tent weights w(k)=min(k,n-k) for k=0,...,n. -/
def tent (n k : ℕ) : ℝ := (min k (n-k) : ℕ)

theorem ends (n : ℕ) : tent n 0 = 0 ∧ tent n n = 0 := by simp [tent]

theorem step (n i : ℕ) (h : i < n) :
    tent n (i+1)-tent n i =
      if 2*i+1 < n then (1:ℝ) else if n < 2*i+1 then -1 else 0 := by
  unfold tent
  split
  · rw [min_eq_left (by omega : i+1 ≤ n-(i+1)),min_eq_left (by omega : i ≤ n-i)]
    push_cast
    ring
  · split
    · rw [min_eq_right (by omega : n-(i+1) ≤ i+1),min_eq_right (by omega : n-i ≤ i)]
      rw [show n-i=n-(i+1)+1 by omega]
      push_cast
      ring
    · rw [min_eq_left (by omega : i ≤ n-i),min_eq_right (by omega : n-(i+1) ≤ i+1),
          show n-(i+1)=i by omega]
      ring

theorem parts (f w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f i-f (i+1))*w (i+1) =
    (∑ i ∈ range n, f i*(w (i+1)-w i)) + f 0*w 0-f n*w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

def imbalance (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, f i*(if 2*i+1 < n then (1:ℝ) else if n < 2*i+1 then -1 else 0)

theorem layers (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f i-f (i+1))*tent n (i+1)) = imbalance f n := by
  rw [parts,(ends n).1,(ends n).2, mul_zero,mul_zero,add_zero,sub_zero]
  unfold imbalance
  refine sum_congr rfl ?_
  intro i hi
  rw [step n i (mem_range.mp hi)]

/-- Layer-cake argument for a spectral bound with arbitrary ordered
    old probabilities. x(i) is a trace-distance contribution of
    the rank-(i+1) projection, before multiplying by the eigenvalue gap. -/
theorem ceiling (f x : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (order : ∀ i < n, f (i+1) ≤ f i)
    (bound : ∀ i < n, x i ≤ tent n (i+1)*s) :
    (∑ i ∈ range n, (f i-f (i+1))*x i) ≤ imbalance f n*s := by
  rw [← layers,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound i (mem_range.mp hi))
    (sub_nonneg.mpr (order i (mem_range.mp hi)))

theorem mixed (n : ℕ) (c : ℝ) : imbalance (fun _ => c) n = 0 := by
  rw [← layers]
  simp

theorem pair (a b p : ℝ) :
    (a*(1+p)/2 + b*(1-p)/2) - (a*(1-p)/2 + b*(1+p)/2) = (a-b)*p := by ring

#print axioms ends
#print axioms step
#print axioms parts
#print axioms layers
#print axioms ceiling
#print axioms mixed
#print axioms pair
end OldReader
