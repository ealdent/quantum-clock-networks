import Formal.ClockFlagSupport

/-!
Read the stored row of the common Hamiltonian directly
from its residual map. Only the comparison term has any
support there, including for arbitrary input vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X)
variable (p : Choice d) (k : Device d X)

theorem last_column :
    tests A B (Meter.ket (p,stored,k)) = Meter.ket (p,Rule.compare,k) := by
  funext t
  rcases t with ⟨q,l,z⟩
  have h (a : Flags) (e : stored ≠ a) :
      row (Meter.ket (p,stored,k)) q a = 0 := by
    funext w
    simp [row,Meter.ket,e]
  change residual A B q (row (Meter.ket (p,stored,k)) q) l z = _
  cases l <;> simp [Offset.residual,h _ (show stored ≠ Offset.start by decide),
    h _ (show stored ≠ both by decide),h _ (show stored ≠ onlyA by decide),
    h _ (show stored ≠ onlyB by decide),h _ (show stored ≠ (false,false,true) by decide),
    h _ (show stored ≠ (true,false,true) by decide),h _ (show stored ≠ (false,true,true) by decide)]
  all_goals simp [dot,row,Meter.ket]

theorem stored_row (u : Space d X → ℂ) :
    row (Offset.gram (tests A B) u) p stored =
      row u p stored - Offset.write (offsets A B) (row u p both) := by
  funext z
  change dot (tests A B (Meter.ket (p,stored,z))) (tests A B u) = _
  rw [last_column]
  simp only [dot,Meter.ket,apply_ite (starRingEnd ℂ),map_zero,map_one,
    ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rfl

end ClockNetwork.Flag
