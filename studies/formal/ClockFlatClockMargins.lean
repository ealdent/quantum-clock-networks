import Formal.ClockFlatClockMatched

/-!
After any diagonal rephasing the partial traces remain
the maximally mixed states. A relative shift and the
unknown common phase are both covered.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
variable {A B : Z → ℝ} {E : ℝ} {x y : Z × Z}


theorem same (b : 2 ≤ Fintype.card Z) {z : Z × Z → ℂ}
    (p : UnitPhases z) (i : Z) :
    EnergyShell.rotate z (clock Z) (i,i) (i,i) = (Fintype.card Z : ℂ)⁻¹ := by
  rw [EnergyShell.rotate,clock,diagonal (by rwa [labels]) (member i),labels,mul_right_comm,
    unit_cancel p,one_mul]

theorem different {z : Z × Z → ℂ} (g : EnergyShell.rotate z (clock Z) x y ≠ 0) :
    x.1 = x.2 ∧ y.1 = y.2 := by
  have c := present (right_ne_zero_of_mul (left_ne_zero_of_mul g))
  exact ⟨selected.mp c.1,selected.mp c.2⟩

theorem left (b : 2 ≤ Fintype.card Z) {z : Z × Z → ℂ} (p : UnitPhases z)
    (i j : Z) : ∑ k, EnergyShell.rotate z (clock Z) (i,k) (j,k) =
    if i = j then (Fintype.card Z : ℂ)⁻¹ else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,sum_eq_single_of_mem i (mem_univ _),same b p]
    exact fun k _ n => Classical.byContradiction fun a => n (different a).1.symm
  rw [if_neg e]
  exact sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((different a).1.trans (different a).2.symm)

theorem right (b : 2 ≤ Fintype.card Z) {z : Z × Z → ℂ} (p : UnitPhases z)
    (i j : Z) : ∑ k, EnergyShell.rotate z (clock Z) (k,i) (k,j) =
    if i = j then (Fintype.card Z : ℂ)⁻¹ else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,sum_eq_single_of_mem i (mem_univ _),same b p]
    exact fun k _ n => Classical.byContradiction fun a => n (different a).1
  rw [if_neg e]
  exact sum_eq_zero fun k _ => Classical.byContradiction fun a =>
    e ((different a).1.symm.trans (different a).2)

end ClockNetwork.FlatClock
