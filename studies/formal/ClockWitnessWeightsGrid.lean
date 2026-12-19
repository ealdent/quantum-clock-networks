import Formal.ClockWitnessSameSpan

/-!
Separate the weights measured in the whole clock grid,
on its matching-time diagonal, and on each wrapped diagonal
of the energy representation. No conditioning on success.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (u : (X × X) × Y → ℂ)

def population := ∑ y, selected A B (slice u y)
def sectionMass (q : ZMod d) := ∑ i, weight (entries A B u q i)
def componentMass (q : ZMod d) := weight (change (tags A B u) q)

theorem pop_le : population A B u ≤ weight u := by
  rw [← slices]
  exact sum_le_sum fun _ _ => selected_bound ..

theorem sum_mass : population A B u = ∑ q, sectionMass A B u q := by
  have j : population A B u =
      ∑ i, ∑ j, weight (extract (grid A B) u (i,j)) := by
    simp only [population,selected,weight,Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [j,group];rfl

theorem sum_components : ∑ q, componentMass A B u q = mass (tags A B u) :=
  fourier_mass _

theorem diagonal_sum : ∑ y, common (direct A) (inverse B) (slice u y) = mass (tags A B u) := by
  simp only [common,mass,weight]
  rw [sum_comm];rfl

theorem success_eq : success A B u =
    mass (tags A B u) + (weight u-population A B u) / d := by
  simp only [success,table,sum_add_distrib,← sum_div,sum_sub_distrib,
    diagonal_sum,slices,same_span,population]

theorem total_weight : mass (tags A B u) ≤ population A B u := by
  rw [← diagonal_sum,population]
  exact sum_le_sum fun i _ =>
    (nested (direct A) (inverse B) (slice u i)).trans_eq (same_span A B (slice u i))

end ClockNetwork.Witness
