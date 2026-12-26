import Formal.ClockCapacityWitness

/-!
The construction using one coherent direction per energy is
minimal among exact isometric representations of this reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped
variable (n : ℕ) [NeZero n] (a : ℝ)

def exactSizes : Set ℕ :=
  {d | ∃ (Z : Type) (_ : Fintype Z) (q : Reference Z),
    Fintype.card Z = d ∧ Nonempty (Copy q (Grouped.reference n a))}

theorem smallest : IsLeast (exactSizes n a) (Fintype.card (Bin n a)) := by
  refine ⟨⟨_,_,packed n a,rfl,⟨embed n a⟩⟩,?_⟩
  rintro d ⟨Z,inst,q,rfl,⟨V⟩⟩
  exact capacity V (Compressed.price n a) rfl (Compressed.full n a)

theorem optimal (p : a ≠ 0) : IsLeast (exactSizes n a) (Compressed.limit n) := by
  rw [← cardinal n p]
  exact smallest n a

theorem guess_capacity (p : a ≠ 0) :
    (∃ d ∈ exactSizes 393 a, d ≤ 2^171) ∧ ∀ d ∈ exactSizes 393 a, 2^170 < d := by
  have b := smallest 393 a
  obtain ⟨v,w⟩ := guessing_size p
  exact ⟨⟨_,b.1,w⟩,fun _ h => v.trans_le (b.2 h)⟩

theorem event_capacity (p : a ≠ 0) :
    (∃ d ∈ exactSizes 263 a, d ≤ 2^160) ∧ ∀ d ∈ exactSizes 263 a, 2^159 < d := by
  have b := smallest 263 a
  obtain ⟨v,w⟩ := binary_size p
  exact ⟨⟨_,b.1,w⟩,fun _ h => v.trans_le (b.2 h)⟩

end ClockNetwork.Capacity
