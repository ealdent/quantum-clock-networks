import Formal.ClockProgramTrace

/-!
One common measurement on one program register. Any fixed ancillary
systems are part of the decoder. Estimates may also fall outside all
the success regions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

structure Test (X J : Type) [Fintype X] [Fintype J] where
  effect : J → Mat X
  positive : ∀ j, (effect j).PosSemidef
  total : ∑ j, effect j ≤ 1

def mass (hit : J → Prop) (p : J → ℝ) :=
  ∑ j, if hit j then p j else 0

def Test.prob (F : Test X J) (σ : Mat X) (j : J) := (F.effect j * σ).trace.re

theorem Test.budget (F : Test X J) :
    ∑ j, (F.effect j).trace.re ≤ (Fintype.card X : ℝ) := by
  have g := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr F.total)
  have e := (Complex.nonneg_iff.mp g.trace_nonneg).1
  simpa [Matrix.trace_sub,Matrix.trace_sum,Complex.re_sum,sub_nonneg] using e

theorem Test.bound (F : Test X J) (σ : I → Mat X) (s : ∀ i, State (σ i))
    (hit : I → J → Prop) (d : ∀ i k j, hit i j → hit k j → i = k) :
    ∑ i, mass (hit i) (F.prob (σ i)) ≤ (Fintype.card X : ℝ) := by
  unfold mass
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) F.budget
  intro j _
  by_cases h : ∃ i, hit i j
  · obtain ⟨i,g⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ u => if_neg fun l => u (d k i j l g)),
      if_pos g]
    exact distinguish (F.positive _) (s _)
  push_neg at h
  simpa [h] using (Complex.nonneg_iff.mp (F.positive j).trace_nonneg).1

theorem Test.count (F : Test X J) (σ : I → Mat X) (s : ∀ i, State (σ i))
    (hit : I → J → Prop) (d : ∀ i k j, hit i j → hit k j → i = k)
    {a : ℝ} (ok : ∀ i, a ≤ mass (hit i) (F.prob (σ i))) :
    (Fintype.card I : ℝ) * a ≤ (Fintype.card X : ℝ) := by
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact (sum_le_sum fun i _ => ok i).trans (F.bound σ s hit d)

end ClockNetwork.ProgramPacking
