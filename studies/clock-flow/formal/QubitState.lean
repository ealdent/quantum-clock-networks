import ClockFlow.OptimalSpin
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A block uses the usual diagonal density and an equatorial Pauli
observable. Its second moment gives exactly the prescribed two forms. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal Gallery Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {N j k : ℕ}

open Matrix
open scoped Matrix ComplexOrder

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def state (s : ℝ) : Block := diagonal ![((1+(s:ℂ))/2), ((1-(s:ℂ))/2)]
def dial (x : ℂ) : Block := !![0, conj x; x, 0]

theorem density (s : ℝ) (p : |s| ≤ 1) :
    (state s).PosSemidef ∧ (state s).trace = 1 := by
  constructor
  · rw [state,posSemidef_diagonal_iff]
    intro i
    obtain ⟨a,b⟩ := abs_le.mp p
    fin_cases i <;> simp [Complex.nonneg_iff] <;> linarith
  simp [state]
  ring

theorem hermitian (x : ℂ) : (dial x).IsHermitian := by
  unfold IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dial]

theorem binary (x : ℂ) (p : ‖x‖ = 1) : dial x * dial x = 1 := by
  have e : x * conj x = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p,one_pow,
    Complex.ofReal_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dial,Matrix.mul_apply,Fin.sum_univ_two,e,mul_comm (conj x) x]

def pair (s : ℝ) (x y : ℂ) := (state s * (dial x * dial y)).trace

theorem covariance (s : ℝ) (x y : ℂ) :
    (pair s x y).re = inner ℝ x y ∧
    (pair s x y).im = inner ℝ x (-(s:ℂ)*Complex.I*y) := by
  have h : pair s x y = ((1+(s:ℂ))/2)*(conj x*y) + ((1-(s:ℂ))/2)*(x*conj y) := by
    simp [pair,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,dial,state]
  change (pair s x y).re = (y*conj x).re ∧
    (pair s x y).im = ((-(s:ℂ)*Complex.I*y)*conj x).re
  rw [h]
  constructor <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end ClockFlow.Spin
