import Formal.ClockOffsetInvariance

/-!
The source terms commute with every Hermitian device
Hamiltonian. They use the flag of one bank and its
own input and act trivially on both banks and the pointer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Witness
variable (F : Operator (Device d X))
def liftDevice : Operator (Space d X) := hold _ _ (hold _ _ F)
def liftSource : Operator (LocalLabels d X) := hold _ _ (hold _ _ (joined F 0))
def liftChecks : Operator (CommonLabels d X) := hold _ _ (hold _ _ F)

theorem lift_sym (h : SymmetricOp F) : SymmetricOp (liftDevice F) := hold_sym _ (hold_sym _ h)

theorem slice (u : Space d X → ℂ) (p : Choice d) (l : Flags) :
    row (liftDevice F u) p l = F (row u p l) := by
  funext x
  simp only [row,liftDevice,held]
  rfl

theorem local_intertwines (i : Bool) (M : Operator (ZMod d)) (u : Space d X → ℂ) :
    localTests i M (liftDevice F u) = liftSource F (localTests i M u) := by
  funext t
  rcases t with ⟨l,y,k,x⟩
  simp only [localTests,liftSource,LinearMap.coe_mk,AddHom.coe_mk,
    held,left_op]
  by_cases h : ready i l
  · simp only [if_pos h]
    unfold port
    simp only [liftDevice,held]
    exact interchange M F (fun a b => u (arrange i a y,l,b)) x k
  simp only [if_neg h,show (fun _ : Device d X => (0:ℂ)) = 0 from rfl,map_zero,Pi.zero_apply]

theorem source_commutes (h : SymmetricOp F) (i : Bool) (φ : Source d) :
    Commute (sourceTerm i φ) (liftDevice F) :=
  gram_commutes _ _ (liftSource F) (lift_sym _ h)
    (hold_sym _ (hold_sym _ (joined_sym _ _ h zero_sym))) (local_intertwines F i (pin φ))

end ClockNetwork.Offset
