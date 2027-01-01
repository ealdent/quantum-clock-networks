import LapseShell

/-! # The signed finite-band transport estimate -/
noncomputable section
namespace ADM.LapseShell.Band
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Finset
set_option maxRecDepth 3400
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def r (n : ℕ) : ℝ := (n:ℝ)+1

theorem r_ge (n : ℕ) : 1 ≤ r n := by simp [r]

theorem r_pos (n : ℕ) : 0 < r n := zero_lt_one.trans_le (r_ge _)

def price (n : ℕ) (x : ℝ) := (8*r n + 7) * x / r n ^ 2

theorem credit (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    price (n+1) x ≤ (8*r n - 1) * x / r n ^ 2 := by
  rw [price,show r (n+1) = r n + 1 by simp [r,add_assoc]]
  have hp := r_pos n
  have hr := r_ge n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ 6*r n - 1 by linarith) hx]

variable (s : Array 1 E)

def U (n : ℕ) := power (s.unit (ray n))
def V (n : ℕ) := power (s.back (ray n))
def M (n : ℕ) := power (s.mark (ray n))

def supply (n : ℕ) := 8 * (s.skew (ray n) 0 / r n) + 16 * s.defect (ray n) 0

theorem edge (n : ℕ) :
    6 * (U s n / r n ^ 2) + price (n+1) (U s (n+1)) ≤
      price n (U s n) + supply s n := by
  have h : 4*(2*r n)*(U s (n+1)-U s n) ≤
      4*(2*r n)*s.skew (ray n) 0 + (U s (n+1)+U s n) +
      4*(2*r n)^2*s.defect (ray n) 0 := by
    unfold U
    rw [← ray_step]
    exact flux_bound _ _ _ _ _
  refine (add_le_add le_rfl (credit n (show 0 ≤ U s (n+1) from power_nonneg _))).trans ?_
  have hp := r_pos n
  rw [price,supply]
  field_simp
  linarith only [h]

theorem transport (N : ℕ) :
    6 * (∑ n ∈ range N, U s n / r n ^ 2) + price N (U s N) ≤
      15 * U s 0 + ∑ n ∈ range N, supply s n := by
  induction N with
  | zero => norm_num [price,r]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,edge s n]
#print axioms r_ge
#print axioms r_pos
#print axioms credit
#print axioms edge
#print axioms transport

end ADM.LapseShell.Band
