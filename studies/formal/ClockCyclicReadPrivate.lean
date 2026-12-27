import Formal.ClockCyclicReadSource

/-!
No local reading discloses the mode weights or phases. Both marginals remain maximally mixed even after diagonal phase changes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


variable {z : Site d → ℂ}

theorem population (h : Law w) (i : Fin d) : source d w (i,i) (i,i) = (d:ℂ)⁻¹ := by
  simp only [source,Matrix.sum_apply,Matrix.smul_apply,ray,Matrix.vecMulVec_apply,
    Pi.star_apply,Complex.star_def,BandClock.diagonal,BandClock.cancel,Complex.real_smul,mul_one,
    ← Complex.ofReal_sum,← sum_div,h.2]
  simp

theorem rotated (h : Law w) (g : UnitPhases z) (i : Fin d) :
    rotate z (source d w) (i,i) (i,i) = (d:ℂ)⁻¹ := by
  rw [rotate,population h,mul_right_comm,unit_cancel g,one_mul]

theorem supported (a : rotate z (source d w) x y ≠ 0) :
    x.1 = x.2 ∧ y.1 = y.2 :=
  matched (right_ne_zero_of_mul (left_ne_zero_of_mul a))

def Private (ρ : Mat (Site d)) :=
  ∀ z, UnitPhases z → ∀ i j : Fin d,
    (∑ k, rotate z ρ (i,k) (j,k)) = (if i = j then (d:ℂ)⁻¹ else 0) ∧
    (∑ k, rotate z ρ (k,i) (k,j)) = (if i = j then (d:ℂ)⁻¹ else 0)

theorem private_clocks (h : Law w) (d : ℕ) : Private (source d w) := by
  intro z g i j
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    constructor
    · rw [sum_eq_single_of_mem i (mem_univ _),rotated h g]
      exact fun k _ n => Classical.byContradiction fun a => n (supported a).1.symm
    rw [sum_eq_single_of_mem i (mem_univ _),rotated h g]
    exact fun k _ n => Classical.byContradiction fun a => n (supported a).1
  rw [if_neg e]
  exact ⟨sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((supported a).1.trans (supported a).2.symm),
    sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((supported a).1.symm.trans (supported a).2)⟩

end ClockNetwork.CyclicRead
