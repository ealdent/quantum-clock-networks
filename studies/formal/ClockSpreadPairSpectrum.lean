import Formal.ClockSpreadPairAffine

/-!
A real unitary turns any specified pair of eigenvalues into a clock block. The same energies and the same delay attain the full triple product of the three eigenvalue gaps.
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

def basis : Mat (Fin 2) := fun i j =>
  if i=j then if i=0 then high else -high else low

def seed (a b : ℝ) : Mat (Fin 2) := Matrix.diagonal fun i => if i=0 then (a:ℂ) else b

theorem unit : BasisChange basis := by
  have h : (high:ℂ)^2 + (low:ℂ)^2 = 1 := by exact_mod_cast show high^2+low^2=1 by rw [left,right,mass]
  rw [BasisChange]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,basis] <;>
    first | ring1 | linear_combination h

theorem realize (a b : ℝ) : changeBasis basis (seed a b) = blend a b base := by
  have h : (high:ℂ)^2 + (low:ℂ)^2 = 1 := by exact_mod_cast show high^2+low^2=1 by rw [left,right,mass]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [changeBasis,seed,Matrix.mul_apply,Fin.sum_univ_two,basis,
      blend,base,ray,Matrix.vecMulVec_apply,vector,
      Complex.real_smul] <;> first | ring1 | linear_combination (b:ℂ) * h

theorem block (a b c u v w : ℝ) :
    imag (blend a u base) (shifted energy (blend b v base) step)
      (shifted energy (blend c w base) (2*step)) = (a-u)*(b-v)*(c-w)/4 := by
  have p (t : ℝ) : (shifted energy base t).IsHermitian := by
    rw [move]
    exact (ray_psd _).isHermitian
  rw [shift,shift,three (show base.IsHermitian from (ray_psd _).isHermitian) (p _) (p _),reached]
  ring

end ClockNetwork.SpreadPair
