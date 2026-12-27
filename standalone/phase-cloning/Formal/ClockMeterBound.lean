import Formal.ClockMeter

/-!
A unit reference and two orthogonal responses. No measurement on
the first clock can give both responses a first Fourier coefficient
of squared magnitude greater than one half.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {n : ℕ} [NeZero n]

theorem superposition_weight (M : Modes X) (a b : ℂ) :
    weight (fun x => a*M.g x+b*M.h x) = Complex.normSq a+Complex.normSq b := by
  apply Complex.ofReal_injective
  rw [← dot_self,adjoint_linear,linear_dot,linear_dot,dot_self,dot_self,
    M.low,M.high,M.distinct,disjoint,Complex.ofReal_one,
    Complex.ofReal_add,← Complex.mul_conj,← Complex.mul_conj]
  ring

theorem real_half : conj half = half := by rw [half,map_inv₀,Complex.conj_ofReal]

theorem half_sq : Complex.normSq half = 1/2 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,half_norm]
  norm_num

def bright (M : Modes X) := fun x => half*M.g x + half*M.h x

theorem bright_unit (M : Modes X) : weight (bright M) = 1 := by
  unfold bright
  rw [superposition_weight,half_sq]; norm_num

theorem bright_overlap (M : Modes X) : dot (bright M) M.g = half ∧
    dot (bright M) M.h = half := by
  unfold bright
  simp only [adjoint_linear,dot_self,M.low,M.high,M.distinct,disjoint M,
    Complex.ofReal_one,real_half,mul_one,mul_zero,zero_add,add_zero,and_self]

namespace Meter
variable (P : Meter n X) (g : X → ℂ) (M : Modes X)
theorem budget :
    Complex.normSq (P.coefficient g M.g) + Complex.normSq (P.coefficient g M.h) ≤ weight g := by
  let a := P.coefficient g M.g
  let b := P.coefficient g M.h
  have k := P.positive_test g (fun x => conj a*M.g x+conj b*M.h x)
  rw [superposition_weight,scale_coeff,Complex.normSq_conj,Complex.normSq_conj] at k
  change 2*(conj a*a+conj b*b).re ≤ _ at k
  rw [mul_comm (conj a),mul_comm (conj b),Complex.mul_conj,Complex.mul_conj,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re] at k
  change Complex.normSq a + Complex.normSq b ≤ _
  linarith

theorem worst (p : weight g = 1) :
    min (Complex.normSq (P.coefficient g M.g)) (Complex.normSq (P.coefficient g M.h)) ≤ 1/2 := by
  have k := P.budget g M
  rw [p] at k
  exact (min_le_iff.mpr (or_iff_not_imp_left.mpr (fun h => by linarith)))

end Meter

end ClockNetwork.Resonance
