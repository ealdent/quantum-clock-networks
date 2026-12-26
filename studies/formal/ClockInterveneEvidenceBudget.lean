import Formal.ClockInterveneEvidenceRate
import Formal.ClockInterveneAuditScore

/-! Choose a grid and repetitions for every sufficiently large integer budget. Each round consumes four clock pairs and four independent meter pairs. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
open Bridge

def grid (N r : ℕ) := Nat.sqrt (N / (8*r))
def rounds (m r : ℕ) := 2*r*m^2

theorem grid_size {N r : ℕ} (p : 0 < r) (h : 32*r ≤ N) :
    2 ≤ grid N r ∧ 4 * rounds (grid N r) r ≤ N ∧
    N < (grid N r + 1)^2 * (8*r) := by
  have v : 0 < 8*r := by positivity
  refine ⟨Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le v).mpr ?_),?_,
    (Nat.div_lt_iff_lt_mul v).mp (Nat.lt_succ_sqrt' _)⟩
  · omega
  rw [rounds,show 4*(2*r*grid N r^2) = grid N r^2*(8*r) by ring]
  exact (Nat.le_div_iff_mul_le v).mp (Nat.le_sqrt'.mp le_rfl)

theorem choice_bound {m : ℕ} (e : 0 < m) : (m+1:ℝ)*ceiling m ≤ 9/4 := by
  have v : 0 < (m:ℝ) := by exact_mod_cast e
  rw [ceiling,Nat.cast_sub (by omega : 1 ≤ m+m),Nat.cast_one,Nat.cast_add,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((m:ℝ)-2)]

theorem rate_bound {N r m : ℕ} (e : 0 < m) (b : N < (m+1)^2*(8*r)) :
    2*(N:ℝ)*ceiling m^2 ≤ 81*r := by
  haveI : NeZero m := ⟨e.ne'⟩
  have h : (N:ℝ) < ((m:ℝ)+1)^2*(8*r) := by exact_mod_cast b
  have u := pow_le_pow_left₀
    (mul_nonneg (by positivity) (Filter.ceiling_positive m).le) (choice_bound e) 2
  linarith only [mul_le_mul_of_nonneg_right h.le (sq_nonneg (ceiling m)),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) r)]

theorem place_count (n : ℕ) : Fintype.card (Places n) = 4*n := by
  simp [Places,Pair]
  ring

theorem amplitude : strength bell bell upper lower = 1/4 := by
  norm_num [strength,bell,Collective.BellLine.source,pairDM,outer,PairTest.bell,
    upper,lower,order,sgn,scale_real,scale_sq]

theorem parameters {r : ℕ} (p : 0 < r) (e : 0 < m) :
    (m:ℝ)^2/(8*(rounds m r:ℝ)*(strength bell bell upper lower)^2) = 1/(r:ℝ) := by
  rw [amplitude,rounds]
  push_cast
  field_simp
  norm_num
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
