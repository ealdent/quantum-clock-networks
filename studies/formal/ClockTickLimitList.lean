import Formal.ClockTickLimitDiagonal

/-!
Allow arbitrary phase settings. The only common data required from the list of states are their diagonal populations and purity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


structure Readings (ρ : Mat Z) (U : I → Mat Z) : Prop where
  state : ∀ i, State (U i)
  populations : ∀ i x, U i x x = ρ x x
  purity_eq : ∀ i, purity (U i) = purity ρ

def Apart (U : I → Mat Z) := ∀ i j, i ≠ j → U i * U j = 0
def sumState (U : I → Mat Z) := ∑ i, U i
def cross (U : I → Mat Z) :=
  ∑ i, ∑ j, if i = j then 0 else (U i * U j).trace.re

theorem sum_hermitian (h : Readings ρ U) : (sumState U).IsHermitian := by
  change (sumState U).conjTranspose = _
  simp only [sumState,Matrix.conjTranspose_sum,(h.state _).positive.isHermitian.eq]

theorem diagonal (h : Readings ρ U) (x : Z) :
    sumState U x x = (Fintype.card I:ℂ)*ρ x x := by
  simp [sumState,Matrix.sum_apply,h.populations]

theorem same (h : Readings ρ U) :
    diagonalMass (sumState U) = (Fintype.card I:ℝ)^2*diagonalMass ρ := by
  simp only [diagonalMass,diagonal h,norm_mul,Complex.norm_natCast,mul_pow,mul_sum]

theorem inner (h : Readings ρ U) :
    purity (sumState U) = (Fintype.card I:ℝ)*purity ρ + cross U := by
  have e : (Fintype.card I:ℝ)*purity ρ = ∑ _ : I, purity ρ := by simp
  rw [e,cross,← sum_add_distrib]
  simp only [sumState,purity,sum_mul,mul_sum,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have r : (ρ*ρ).trace.re = ∑ j, if i = j then (U i * U j).trace.re else 0 := by
    rw [sum_ite_eq,if_pos (mem_univ i)]
    exact (h.purity_eq i).symm
  rw [r,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Matrix.trace_mul_comm (U j)];split <;> simp

end ClockNetwork.TickLimit
