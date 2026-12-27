import Formal.ClockSpectrumList

/-!
The 28 labels are exhaustive. Counting the labels counts distinct
energies, even though the eigenspaces can have high multiplicity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

theorem indexed (t : ℝ) : Candidate t ↔ ∃ i, t = levels i := by
  simp only [Candidate,roots0.1,roots1.1,roots2.1,roots3.1,roots4.1,roots5.1,
    levels,Fin.exists_fin_succ,Fin.exists_fin_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    or_false]
  rw [← eq_iff_iff]
  ac_rfl

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (h : weight φ=1) (k : weight ψ=1)
include h k

theorem label (t : ℝ) (s : Level (Offset.law A B φ ψ) t) : ∃ i, t = levels i :=
  (indexed t).mp (inclusion A B φ ψ h k t s)

theorem spectrum (hd : 2 ≤ d) :
    {t | Level (Offset.law A B φ ψ) t} = Set.range levels := by
  ext t
  simp only [Set.mem_setOf_eq,exact_levels A B φ ψ h k hd,indexed,Set.mem_range]
  exact exists_congr fun _ => eq_comm

theorem count (hd : 2 ≤ d) :
    Set.ncard {t | Level (Offset.law A B φ ψ) t} = 28 := by
  rw [spectrum A B φ ψ h k hd,Set.ncard_range_of_injective ordered.injective]
  simp

end ClockNetwork.Spectrum
