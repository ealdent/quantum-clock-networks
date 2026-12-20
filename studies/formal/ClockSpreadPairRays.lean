import Formal.ClockSpreadPairAngle

/-!
Exact triple trace. The vectors have adjacent overlap arc even across the wrap, so their cyclic trace is its cube.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open CycleSpread (ListOf Profile imag)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

def vector (z : ℂ) (i : Fin 2) := if i=0 then (high:ℂ) else (low:ℂ)*z

def energy (i : Fin 2) := if i=0 then (0:ℝ) else 1

def base := ray (vector 1)

theorem overlap (z w : ℂ) (p : conj z * w = omega) :
    dotProduct (star (vector z)) (vector w) = arc := by
  simp only [dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.star_def,vector,
    if_true,one_ne_zero,if_false,map_mul,Complex.conj_ofReal]
  rw [arc,← left,← right,← p]
  push_cast
  ring

theorem trace_vectors (x y z : Z → ℂ) :
    (ray x * ray y * ray z).trace = dotProduct (star x) y *
      dotProduct (star y) z * dotProduct (star z) x := by
  rw [ray,ray,ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec,smul_dotProduct,dotProduct_smul,dotProduct_comm x,
    smul_eq_mul,smul_eq_mul]

theorem pure : (base * ray (vector omega) * ray (vector (conj omega))).trace =
    ⟨1/4,1/4⟩ := by
  rw [base,trace_vectors,overlap _ _ (by simp),overlap _ _ CycleProbe.primitive.2,
    overlap _ _ (by simp),← extremal,pow_succ,pow_two]

omit [Fintype Z] in
theorem rotated (d : Z → ℂ) (x : Z → ℂ) :
    rotate d (ray x) = ray (d*x) := by
  ext i j
  simp only [rotate,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,Pi.mul_apply,
    map_mul]
  ring

theorem move (t : ℝ) :
    shifted energy base t = ray (vector (ToneRead.spin t)) := by
  rw [ExchangeRead.shifted,base,rotated]
  congr 1
  funext i
  fin_cases i <;> simp [vector,energy,ExchangeRead.phase,ToneRead.spin,rotation,mul_comm]

theorem reached :
    imag base (shifted energy base step) (shifted energy base (2*step)) = 1/4 := by
  rw [imag,move,move,third,next,pure]

end ClockNetwork.SpreadPair
