import Formal.ClockUniversalSeparation

/-!
At the zero settings, the free contribution and both
pin penalties are diagonal on cells. All transitions
come from the five-word graph.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (p : Choice d) (l : Flags)
theorem cell_free :
    liftDevice L.free (cell L.A L.B p l) =
      (L.energy:ℂ) • cell L.A L.B p l := by
  have w : Eigen L.free L.energy (answer L.A L.B p l) := by
    rw [← intended]
    exact sector _ _ _ L.preserves _ L.preserves.init p l
  funext t
  rcases t with ⟨q,m,k⟩
  change row (liftDevice L.free _) q m k =
    ((L.energy:ℂ) • row (cell L.A L.B p l) q m) k
  rw [Offset.slice,cell_row]
  split
  · exact congrFun w k
  simp

theorem diag_term (i : Bool) :
    sourceTerm i (Meter.ket 0) (cell L.A L.B p l) =
      (mark i 0 p l:ℂ) • cell L.A L.B p l := by
  rw [apply_sharp,mark]
  split <;> simp

def diagonal := (L.energy:ℂ) + (L.a:ℂ)*((mark true 0 p l:ℂ)+(mark false 0 p l:ℂ))

theorem base_action (h : valid l) :
    Offset.joint L.A L.B (Meter.ket 0) (Meter.ket 0) L.free L.a (cell L.A L.B p l) =
    diagonal L p l • cell L.A L.B p l + (L.a:ℂ) • graphForm (cell L.A L.B p) l := by
  rw [Offset.joint,LinearMap.add_apply,LinearMap.smul_apply,cell_free,Offset.law,
    LinearMap.add_apply,LinearMap.add_apply,diag_term,diag_term,graph_action _ _ _ _ h,
    diagonal,add_smul,mul_smul,add_smul,smul_add,smul_add,smul_add]
  abel

end ClockNetwork.Universal
