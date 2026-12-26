import Formal.ClockCloningLoads

/-!
The successful operation may contain any finite number of
components. The two fidelity scores condition on a single common
success probability. Input by input, the loads may not exceed one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Ensemble

variable (A : J → Piece d)

def fits := ∀ i, ∑ j, (A j).load i ≤ 1
def amount := ∑ j, (A j).mass
def single := ∑ j, (A j).first
def both := ∑ j, (A j).joint
def probability := amount A / d
def localScore := single A / ((d:ℝ)*amount A)
def jointScore := both A / ((d:ℝ)^2*amount A)

theorem dp (d : ℕ) [NeZero d] : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)

theorem line (h : 0 ≤ a) (s : (d:ℝ) * amount A * accuracy d a ≤ single A) :
    (∑ j, (A j).adjusted a * totalPrice d a) ≤
      (d:ℝ)^2 * amount A * optimum d a := by
  simp only [Piece.adjusted,← sum_mul,sum_sub_distrib,← mul_sum,optimal_score h]
  have w : totalPrice d a = d * factor d a :=
    (mul_div_cancel₀ _ (dp d).ne').symm
  rw [w]
  unfold amount single at *
  have z := mul_le_mul_of_nonneg_left s
    (mul_nonneg h (mul_pos (dp d) (factor_pos (d:=d) h)).le)
  linear_combination z

theorem frontier (h : 0 ≤ a) (t : 0 < amount A) (s : accuracy d a ≤ localScore A) :
    jointScore A ≤ optimum d a := by
  have p := dp d
  rw [localScore,le_div_iff₀ (by positivity),mul_comm] at s
  rw [jointScore,div_le_iff₀ (by positivity),mul_comm]
  exact (sum_le_sum fun j _ => (A j).support h).trans (line A h s)

theorem tight (h : 0 ≤ a) (t : 0 < amount A)
    (s : accuracy d a ≤ localScore A) (f : optimum d a ≤ jointScore A) :
    ∀ j, (A j).Equality a := by
  have p := dp d
  rw [localScore,le_div_iff₀ (by positivity),mul_comm] at s
  rw [jointScore,le_div_iff₀ (by positivity),mul_comm] at f
  have u : both A = ∑ j, (A j).adjusted a * totalPrice d a :=
    le_antisymm (sum_le_sum fun _ _ => Piece.support _ h) ((line A h s).trans f)
  exact fun j => (sum_eq_sum_iff_of_le (fun i _ => (A i).support h)).mp u j (mem_univ _)

theorem cost (h : 0 ≤ a) (g : fits A) (t : 0 < amount A)
    (s : accuracy d a ≤ localScore A) (f : optimum d a ≤ jointScore A) :
    probability A ≤ success d a := by
  have y := tight A h t s f
  unfold probability success
  apply div_le_div_of_nonneg_right _ (dp d).le
  rw [le_div_iff₀ (peak_pos h),amount,sum_mul]
  simp_rw [fun j => (A j).ratio h (y j)]
  rw [← sum_mul,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith [g (center d),g (upper d)]) (volume_pos h).le
end Ensemble

end ClockNetwork.Cloning
