import LapseFirstPatch

/-! # A uniform summable envelope for the lower-order terms -/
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

variable {l m : R} (P : Patch l m)

open Band (r r_pos)

/-- The two squared quadratures on each endpoint of the edge, with a
summable allowance for division by the frequency. -/
def bill (A : R →ₗ[ℝ] ℝ) (n : ℕ) :=
  P.powerAt A n + P.powerAt A (n+1) + 1 / r n ^ 2

theorem bill_pos (A : R →ₗ[ℝ] ℝ) (n : ℕ) : 0 ≤ bill P A n := by
  unfold bill Patch.powerAt
  positivity

theorem ratio_sq (n : ℕ) :
    1 / r n ^ 2 ≤ 2 * (1 / r n - 1 / r (n+1)) := by
  rw [show r (n+1) = r n + 1 by simp [r,add_assoc]]
  have h := r_pos n
  field_simp
  linarith [Band.r_ge n]

theorem reserve (N : ℕ) : ∑ n ∈ range N, 1 / r n ^ 2 ≤ (2:ℝ) := by
  refine (sum_le_sum fun n _ => ratio_sq n).trans ?_
  rw [← mul_sum, sum_sub_distrib]
  have ht := sum_range_sub (fun n => (1:ℝ)/r n) N
  rw [sum_sub_distrib] at ht
  have h := one_div_nonneg.mpr (r_pos N).le
  rw [show r 0 = 1 by simp [r],div_one] at ht
  linarith

theorem bill_total {A : R →ₗ[ℝ] ℝ} (ha : ∀ p, A p ^ 2 ≤ avg (p*p)) (N : ℕ) :
    ∑ n ∈ range N, bill P A n ≤ 2*P.K+2 := by
  have hb (j) : ∑ n ∈ range j, P.powerAt A n ≤ P.K := by
    simpa using P.budget A (B:=1) (by simpa using ha) (range j)
  have hm := hb (N+1)
  rw [sum_range_succ'] at hm
  have hn : 0 ≤ P.powerAt A 0 := by unfold Patch.powerAt; positivity
  simp only [bill,sum_add_distrib]
  linarith only [hb N,hm,hn,reserve N]

theorem bill_edge (A : R →ₗ[ℝ] ℝ) (n : ℕ) :
    (|A (cx P n)| + |A (sx P n)|) / r n ≤ 2 * bill P A n := by
  have h (a b : ℝ) : |a+b| / r n ≤ a^2 + b^2 + 1 / r n ^ 2 := by
    rw [div_eq_mul_one_div,← one_pow 2,← div_pow]
    nlinarith only [sq_nonneg (|a+b| - 1 / r n),sq_abs (a+b),sq_nonneg (a-b),
      sq_nonneg (1 / r n)]
  simp only [cx,sx,map_add,add_div,bill,Patch.powerAt]
  nlinarith only [h (A (P.C n)) (A (P.C (n+1))), h (A (P.S n)) (A (P.S (n+1))),
    sq_nonneg (A (P.C n)),sq_nonneg (A (P.C (n+1))),sq_nonneg (A (P.S n)),sq_nonneg (A (P.S (n+1)))]

#print axioms bill_pos
#print axioms ratio_sq
#print axioms reserve
#print axioms bill_total
#print axioms bill_edge

end ADM.LapseShell.First
