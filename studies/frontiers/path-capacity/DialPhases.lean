import Frontiers.path_capacity.extensions.DialFilter

/-! Unlike the information matrix, the postselection test uses a phase matrix with unit diagonal and no population weights. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace Example
open PathClock.Dial

def A := (1 + 7*cos 1)/8
def B := (1 + 7*cos 2)/8

theorem transform (g : ℝ) :
    (∫ t : Interval, wave (g*(t.val-1/2)) ∂law) = (((1+7*cos (g/2))/8 : ℝ):ℂ) := by
  have add : wave (g/2) + wave (-(g/2)) = (↑(2 * cos (g/2)) : ℂ) := by
    rw [wave_neg,Complex.star_def,Complex.add_conj,wave_re]
  rw [law,integral_tickets _ Dial.positive,Fin.sum_univ_succ]
  norm_num [weights,dates,Fin.sum_univ_succ,Complex.real_smul,show wave 0 = 1 by simp [wave],
    show g * -(1/2) = -(g/2) by ring,show g * (1/2) = g/2 by ring]
  push_cast at add
  linear_combination 7 / 16 * add

theorem entry (i j : Fin 3) :
    centered i j = (((1+7*cos ((clock.energy j-clock.energy i)/2))/8:ℝ):ℂ) := by
  rw [← transform]
  simp only [centered,U,Clock.propagator,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    Pi.star_apply,raw,submatrix_apply,screen,weight,Matrix.of_apply,Measure.restrict_univ,
    density,label]
  rw [← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [← wave_neg,← wave_add,← wave_add]
  congr 1
  ring

theorem matrix : centered = toComplex (PathCode.chain 1 1 A B) := by
  ext i j
  rw [entry,toComplex,Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> norm_num [clock,PathCode.chain,A,B]

theorem real_iff {M : RMat (Fin 3)} (hm : M.IsHermitian) :
    (toComplex M).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h => ⟨hm,fun x => ?_⟩,toComplex_posSemidef⟩
  have m := h.2 (fun i => (x i:ℂ))
  have e : star (fun i => (x i:ℂ)) ⬝ᵥ (toComplex M *ᵥ (fun i => (x i:ℂ))) =
      ((star x ⬝ᵥ (M *ᵥ x):ℝ):ℂ) := by
    simp [dotProduct,mulVec,toComplex]
  rw [e] at m
  simpa using (Complex.nonneg_iff.mp m).1

theorem real_test (q : ℝ) :
    fits clock law q ↔ (PathCode.chain (1-q) (1-q) (-q*A) (-q*B)).PosSemidef := by
  rw [test,matrix,← real_iff (PathCode.reflected _ _ _ _)]
  have e : 1 - q • toComplex (PathCode.chain 1 1 A B) =
      toComplex (PathCode.chain (1-q) (1-q) (-q*A) (-q*B)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PathCode.chain,toComplex,Complex.real_smul]
  rw [e]

end Example

end
end RemoteTime
