import LapsePairMetric

/-! # Symmetric Cesàro sums of the signed flux -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

def pairSum {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) : E :=
  ∑ k ∈ range N, ((∑ n ∈ range k, f n) + ∑ n ∈ range (k+1), f n)

theorem pair_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    pairSum f (N+1) = pairSum f N + ((∑ n ∈ range N, f n) +
      ∑ n ∈ range (N+1), f n) := sum_range_succ _ _

theorem map_pair {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F] (L : G) (f : ℕ → E) (N : ℕ) :
    L (pairSum f N) = pairSum (fun n => L (f n)) N := by
  simp only [pairSum, map_sum, map_add]

theorem pair_add (f g : ℕ → ℝ) (N : ℕ) :
    pairSum (fun n => f n + g n) N = pairSum f N + pairSum g N := by
  simp only [pairSum, sum_add_distrib]
  ring

theorem pair_mul (b : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    pairSum (fun n => b * f n) N = b * pairSum f N := by
  simp only [pairSum, mul_sum, mul_add]

theorem pair_bound {f : ℕ → ℝ} {C : ℝ} (h : ∀ m, |∑ k ∈ range m, f k| ≤ C) (N : ℕ) :
    |pairSum f N| ≤ (N:ℝ) * (2*C) := by
  unfold pairSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul,two_mul] using
    sum_le_sum (s:=range N) (fun k _ => (abs_add_le _ _).trans (add_le_add (h k) (h (k+1))))

#print axioms pair_succ
#print axioms map_pair
#print axioms pair_add
#print axioms pair_mul
#print axioms pair_bound

end ADM.LapseShell.First
