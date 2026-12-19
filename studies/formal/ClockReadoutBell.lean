import Formal.ClockPairFringe

/-!
An unconditional score for every normalized ground state. The error
bound holds for arbitrary normalized vectors on the raw product space.
The Bell settings need neither a position measurement nor a color label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Intervention Readout

variable (i : ZMod n) (v : Axes)

omit [NeZero q] in
theorem point {w : Wall.Index n q → ℂ} (z : Basis n q) :
    (conj (chorus w z) * term i v (chorus w) z).re =
    ratio i v z.2 * Complex.normSq (chorus w z) := by
  by_cases a : Allowed z
  · rw [collapse_term i v w a,mul_left_comm,mul_comm (conj _),Complex.mul_conj,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  have u : chorus w z = 0 := by simp [chorus,sheet,a]
  rw [u,map_zero,zero_mul,Complex.zero_re,map_zero,mul_zero]

def result (n : ℕ) := 2 * (1 - oneP n + v.c * twoP n + v.s * oneP n)

theorem counted (w : Wall.Index n q → ℂ) :
    Bell.score (setup i v) (chorus w) =
    2 * (weight (chorus w) - chance (chorus w) (copied i) +
      v.c * chance (chorus w) (chain i) + v.s * chance (chorus w) (copied i)) := by
  rw [score_eq]
  congr 1
  simp only [point,weight,chance,hit,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold ratio
  split_ifs <;> ring

variable (e : (n:ZMod q) ≠ 0)
include e
theorem ideal_score {d : Wall.Index n q → ℂ} (s : Wall.Aligned d) :
    Bell.score (setup i v) (ideal (fair _) d) = result v n := by
  let w := fun r => level (fixed (graph n)) * d r
  have a := counted i v w
  change Bell.score _ (ideal (fair _) d) = 2 * (weight (ideal (fair _) d) -
    chance (ideal (fair _) d) (copied i) + v.c * chance (ideal (fair _) d) (chain i) +
    v.s * chance (ideal (fair _) d) (copied i)) at a
  rw [a,ideal_unit _ e d s,ideal_law _ e _ d s,ideal_law _ e _ d s,
    one_receipt,two_receipts,result]

variable (u : Psi n q)
theorem robust (p : weight u = 1) :
    (Bell.score (setup i v) u - result v n)^2 ≤
      64 * Wall.amplification n * localEnergy (fair _) u := by
  obtain ⟨d,s,c,r⟩ := approximation (fair _) e u
  rw [← ideal_score i v e s,mul_assoc]
  exact (Bell.continuity _ _ _ p (ideal_unit _ e d s) c).trans
    (mul_le_mul_of_nonneg_left r (by norm_num))

theorem score_ground (p : weight u = 1) (z : localEnergy (fair _) u = 0) :
    Bell.score (setup i v) u = result v n := by
  have k := robust i v e u p
  rw [z,mul_zero] at k
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

end ClockNetwork.Fresh
