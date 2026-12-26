import Formal.ClockUniversalFree

/-!
The reference can have any finite Hamiltonian. Its
action preserves the clock cell while the propagation
part preserves the ancillary vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
theorem map_graph {D E : Type} [AddCommGroup D] [AddCommGroup E]
    (g : D → E) (a : ∀ x y, g (x+y) = g x + g y) (b : ∀ x y, g (x-y) = g x - g y)
    (z : g 0 = 0) (f : Flags → D) (l : Flags) :
    g (graphForm f l) = graphForm (fun k => g (f k)) l := by
  have t (e : Prop) [Decidable e] (x : D) :
      g (if e then x else 0) = if e then g x else 0 := by split <;> simp [z]
  simp only [graphForm,difference,a,t,b]

def tensor (X : Type) (r : Y → ℂ) : Offset.Map X (X × Y) where
  toFun u := Apparatus.product u r
  map_add' u v := by funext z;simp [Apparatus.product,add_mul]
  map_smul' c u := by funext z;simp [Apparatus.product,mul_assoc]

variable (L : Model d X Y) (p : Choice d) (l : Flags) (r : Y → ℂ)
theorem extended (h : valid l) :
    jointLaw L (Meter.ket 0) (Meter.ket 0) (col L p l r) =
    diagonal L p l • col L p l r + (L.a:ℂ) • graphForm (fun k => col L p k r) l +
      col L p l (L.ref r) := by
  rw [jointLaw,col,tensor_action,base_action L p l h]
  let V := tensor (Space d X) r
  change V (_ + _) + _ = _
  rw [map_add,map_smul,map_smul,map_graph V (map_add V) (map_sub V) (map_zero V)]
  rfl

end ClockNetwork.Universal
