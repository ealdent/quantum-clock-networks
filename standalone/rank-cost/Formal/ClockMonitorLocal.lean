import Formal.ClockEventForget

/-!
An observer can read the pointer jointly with an
independent reference. It can use the final flag as
a classical control. No earlier wire is accessible.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
abbrev Site (d : ℕ) (X : Type) := Choice d × Flags × X × X
abbrev View (d : ℕ) (Y : Type) := ZMod d × Y
abbrev Lab (d : ℕ) (X Y : Type) := Space d X × Y
abbrev Test (d : ℕ) (Y : Type) := Bool → Operator (View d Y)

def split : Site d X × View d Y ≃ Lab d X Y where
  toFun
    | ((p,l,z),(j,y)) => ((p,l,z,j),y)
  invFun
    | ((p,l,z,j),y) => ((p,l,z),(j,y))
  left_inv _ := rfl
  right_inv _ := rfl
def watch (M : Test d Y) (X : Type) : Operator (Lab d X Y) :=
  byLabel split (fun t => M t.2.1.2.2)
def packet (j : ZMod d) (r : Y → ℂ) := product (Meter.ket j) r
def chance (M : Test d Y) (r : Y → ℂ) (c : Bool) (j : ZMod d) :=
  mean (M c) (packet j r)

variable (M : Test d Y) (r : Y → ℂ)
variable (e : ∀ c, Effect (M c)) (h : weight r = 1)

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem at_view (u : Lab d X Y → ℂ) (p : Choice d) (l : Flags) (z : X × X)
    (j : ZMod d) (y : Y) :
    watch M X u ((p,l,z,j),y) =
      M l.2.2 (fun t => u ((p,l,z,t.1),t.2)) (j,y) := rfl

include h in
theorem packet_mass (j : ZMod d) : weight (packet j r) = 1 := by
  rw [packet,mass_product,ket_unit,h,one_mul]

include e in
theorem watch_effect : Effect (watch M X) := by
  exact byLabel_effect _ _ (fun _ => e _)

include e h in
theorem range (c : Bool) (j : ZMod d) : chance M r c j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(e c).lower _,((e c).upper _).trans_eq (packet_mass r h _)⟩

end ClockNetwork.Monitor
