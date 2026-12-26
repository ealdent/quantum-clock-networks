import Formal.ClockMonitorEstimates

/-!
Subtract the midpoint of the pre-write response range.
Then the two radii fit inside the permitted contrast.
This controls the difference between measuring before
and after the full unitary, including its complement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (f : Bool → ZMod d → ℝ) (b : ℝ) (k : close f b)
variable (A B : Family (ZMod d) X)
def face (c : Bool) (X : Type) : Operator (Device d X) := paint (fun t => f c t.2)
def hand : Operator (Flag.Window d) := paint (fun t => f t.1 t.2)
def meter (Y : Type) (c : Bool) : Operator (View d Y) := paint (fun t => f c t.1)
def jump (w : Device d X → ℂ) :=
  face f true X (Offset.write (offsets A B) w) -
    Offset.write (offsets A B) (face f false X w)

include k in
theorem midpoint : ∃ c r : ℝ, 0 ≤ r ∧ r ≤ b ∧
    (∀ i, |f false i - c| ≤ r) ∧ ∀ j, |f true j - c| ≤ b-r := by
  obtain ⟨x,_,g⟩ := exists_min_image univ (f false) univ_nonempty
  obtain ⟨y,_,w⟩ := exists_max_image univ (f false) univ_nonempty
  refine ⟨(f false x + f false y)/2,(f false y-f false x)/2,?_,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr (g y (mem_univ _))) (by norm_num)
  · linarith [(abs_le.mp (k x 0)).2,(abs_le.mp (k y 0)).1]
  · intro i
    rw [abs_le]
    constructor <;> linarith [g i (mem_univ _), w i (mem_univ _)]
  intro i
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (k x i)).2,(abs_le.mp (k y i)).1]

include k in
theorem jump_bound (w : Device d X → ℂ) :
    weight (jump f A B w) ≤ b^2*weight w := by
  obtain ⟨c,r,a,e,u,v⟩ := midpoint f b k
  let W := Offset.write (offsets A B)
  have g : Offset.Isometric W := write_norm _
  have i : weight (face f true X (W w) - (c:ℂ) • W w) ≤ (b-r)^2*weight w :=
    (paint_bound _ _ _ (fun z => v _) _).trans_eq (by rw [g])
  have h : weight (W (face f false X w - (c:ℂ) • w)) ≤ r^2*weight w := by
    rw [g]
    exact paint_bound _ _ _ (fun z => u _) _
  have m := add_radii _ _ (weight_nn _) (sub_nonneg.mpr e) a i h
  rw [map_sub,map_smul,sub_sub_sub_cancel_right,sub_add_cancel] at m
  exact m

end ClockNetwork.Monitor
