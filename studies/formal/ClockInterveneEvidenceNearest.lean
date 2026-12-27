import Formal.ClockInterveneEvidenceCenters
import Formal.ClockInterveneEvidenceNoise

/-! Score the observed statistic against predictions along one diagonal. A tie is a loss. The target error bound uses a single second moment, with no union over competing labels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
def nearest (z : Question m → ℂ) (q : Question m) (v : Fin n → Sheet) :=
  -‖deviation v (z q)‖

def separatedBy (z : Question m → ℂ) (d : ℝ) :=
  ∀ q w, difference q = difference w → q ≠ w → 2*d ≤ ‖z q - z w‖

variable {z : Question m → ℂ} {d : ℝ}

theorem missed (k : separatedBy z d) (q : Question m) (v : Fin n → Sheet)
    (h : ¬ wins difference (nearest z) q v) :
    n*d ≤ ‖deviation v (z q)‖ := by
  unfold wins at h
  push_neg at h
  obtain ⟨w,p,g,t⟩ := h
  simp only [nearest,neg_le_neg_iff] at t
  linarith [two_deviations v (z q) (z w),
    mul_le_mul_of_nonneg_left (k q w g.symm p.symm) (Nat.cast_nonneg (α := ℝ) n)]

theorem per_choice (a : 0 < d) (b : 0 < n) (k : separatedBy z d)
    (q : Question m) {p : Sheet → ℝ} (s : Prob p) (u : estimates p (z q)) :
    1 - 1 / (2*n*d^2) ≤
    ∑ v, if wins difference (nearest z) q v then copies n p v else 0 := by
  have f := valid_copies s n
  have e := second s u n
  have j : ((n:ℝ)*d)^2 * (1 -
      ∑ v, if wins difference (nearest z) q v then copies n p v else 0) ≤ n/2 := by
    refine le_trans ?_ e
    rw [← f.total,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun v _ => ?_
    split
    · rw [sub_self,mul_zero]
      exact mul_nonneg (sq_nonneg _) (f.pos _)
    rename_i h
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (missed k q v h) _) (f.pos _)
  have c : 0 < (n:ℝ) := by exact_mod_cast b
  have w : ((n:ℝ)*d)^2 * (1/(2*n*d^2)) = n/2 := by field_simp
  rw [← w] at j
  linarith only [le_of_mul_le_mul_left j (by positivity)]

theorem per_bank [NeZero m] (a : 0 < d) (b : 0 < n) (k : separatedBy z d)
    {p : Question m → Sheet → ℝ} (s : ∀ q, Prob (p q)) (u : ∀ q, estimates (p q) (z q)) :
    1 - 1 / (2*n*d^2) ≤ score difference (nearest z) (sequenceLaw n p) := by
  have g := sum_le_sum (s := univ) fun q _ => per_choice a b k q (s q) (u q)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at g
  exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr g
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
