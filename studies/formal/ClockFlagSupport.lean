import Formal.ClockFlagCommutation

/-!
An invariant local observable has a common eigenvalue
on the idle label and all the stored labels. It suffices
to inspect the preparation with two uniform sources.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X)

theorem nonzero_entry (i : ZMod d) :
    ∃ z, (offsets A B).vec i z ≠ 0 := by
  by_contra! h
  have e := (offsets A B).orth i i
  simp [dot,h] at e

theorem flat_entries (p : Choice d) :
    inputs (Offset.flat d) (Offset.flat d) p ≠ 0 := by
  change amp d * amp d ≠ 0
  rw [amp_norm]
  exact div_ne_zero one_ne_zero (by exact_mod_cast NeZero.ne d)

variable (M : Operator (Window d))
theorem on_packet {c : ℂ}
    (e : lift M X (prepare A B (Offset.flat d) (Offset.flat d)) =
      c • prepare A B (Offset.flat d) (Offset.flat d))
    (p : Choice d) (a b : Bool) : M (packetAt p a b) = c • packetAt p a b := by
  obtain ⟨z,h⟩ := nonzero_entry A B (lag p (a,b,false))
  have g := congrArg (fun u => part u p a b z) e
  let w := inputs (Offset.flat d) (Offset.flat d)
  change M (part (encode A B w) p a b z) = c • part (encode A B w) p a b z at g
  rw [slices,map_smul,smul_comm c] at g
  exact smul_right_injective _ (mul_ne_zero (mul_ne_zero Offset.amp_ne (flat_entries p)) h) g

theorem on_labels (s : SymmetricOp M) (e : Commute (Offset.gram (tests A B)) (lift M X)) :
    ∃ c : ℂ, M (idle d) = c • idle d ∧ ∀ i, M (label i) = c • label i := by
  obtain ⟨c,w⟩ := scalar_on_history A B M (Offset.flat d) (Offset.flat d) s e flat_unit flat_unit
  have r : M (idle d) = c • idle d := on_packet A B M w (0,0) false false
  refine ⟨c,r,fun i => ?_⟩
  have g : M (tag 1 i) = c • tag 1 i := by
    simpa [packetAt] using on_packet A B M w (i,0) true true
  rw [as_sum,Complex.ofReal_one,one_smul,map_add,r,smul_add] at g
  exact add_left_cancel g

end ClockNetwork.Flag
