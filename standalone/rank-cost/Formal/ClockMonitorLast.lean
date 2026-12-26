import Formal.ClockMonitorPacket

/-!
Compute the last row of the full Hamiltonian for a
state supported just before the write. The reference,
the private sources and the free clock energy contribute
nothing on that row.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ)
variable (p : Choice d) (l : Flags) (s j : ZMod d)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
variable (w : View d Y → ℂ)

theorem before_zero (z : Device d X) :
    (fun y => put L p both s w ((p,stored,z),y)) = 0 := by
  funext y
  simp [put,show stored ≠ both by decide]

theorem no_source (i : Bool) (h : weight φ = 1) (u : Space d X → ℂ) :
    row (sourceTerm i φ u) p stored = 0 := by
  funext z
  rw [row,Tolerance.wire_entry _ _ h]
  cases i <;> simp [Offset.ready,stored]

include hφ hψ in
theorem last (y : Y) :
    sect (jointLaw L φ ψ (put L p both s w)) y p stored =
      (-(L.a:ℂ)) • Offset.write (offsets L.A L.B) (sect (put L p both s w) y p both) := by
  let u := put L p both s w
  let v := fun x => u (x,y)
  have g : row v p stored = 0 := by
    rw [show row v p stored = _ from put_section L p both s w p stored y]
    simp [show stored ≠ both by decide]
  have j : row (Offset.joint L.A L.B φ ψ L.free L.a v) p stored =
      (-(L.a:ℂ)) • Offset.write (offsets L.A L.B) (row v p both) := by
    change row (liftDevice L.free v) p stored + (L.a:ℂ) •
      (row (Offset.gram (tests L.A L.B) v) p stored + row (sourceTerm true φ v) p stored +
        row (sourceTerm false ψ v) p stored) = _
    rw [Offset.slice,Flag.stored_row,no_source p _ _ hφ,no_source p _ _ hψ,
      g,map_zero,zero_add,add_zero,add_zero,zero_sub,smul_neg,neg_smul]
  funext z
  change Offset.joint L.A L.B φ ψ L.free L.a v (p,stored,z) +
    L.ref (fun t => put L p both s w ((p,stored,z),t)) y = _
  rw [before_zero,map_zero,Pi.zero_apply,add_zero]
  exact congrFun j z

end ClockNetwork.Monitor
