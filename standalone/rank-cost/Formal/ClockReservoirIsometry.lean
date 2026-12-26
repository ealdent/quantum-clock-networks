import Formal.ClockReservoirShift

/-!
Transfer the entire system energy into auxiliary
coordinates. This preserves norms for arbitrary inputs,
including states entangled with the reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Witness Selection
open scoped ComplexConjugate
variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
variable (u : X × Y → ℂ)
theorem deposit_iso : weight (deposit B r T u) = weight u := by
  rw [weight,Fintype.sum_prod_type]
  change ∑ i, weight (T.move i (rowIn B u i)) = _
  simp only [T.iso]
  simp only [weight,rowIn]
  rw [sum_comm,Fintype.sum_prod_type,sum_comm (f:=fun x y => Complex.normSq (u (x,y)))]
  refine sum_congr rfl fun y _ => ?_
  let v := fun x => u (x,y)
  change weight (component B v) = weight v
  apply Complex.ofReal_injective
  rw [← dot_self,parseval,dot_self]

theorem row_chain (i : I) :
    rowIn B (joined H r.law u) i =
      r.law (rowIn B u i) + (B.energy i:ℂ) • rowIn B u i := by
  funext y
  have g :
      dot (B.vec i) (fun x => r.law (fun j => u (x,j)) y) = r.law (rowIn B u i) y := by
    change _ = r.law (fun j => ∑ x, conj (B.vec i x) * u (x,j)) y
    rw [entries r.law,dot]
    simp only [entries r.law (fun j => u (_,j)),mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  let v := fun x => u (x,y)
  let w := fun x => r.law (fun j => u (x,j)) y
  change dot (B.vec i) (H v + w) = r.law (rowIn B u i) y + (B.energy i:ℂ)*component B v i
  rw [dot_add_r,show dot (B.vec i) w = _ from g,add_comm]
  exact congrArg (r.law (rowIn B u i) y + ·) (diagonalize B v i)

theorem transfers :
    deposit B r T (joined H r.law u) = hold I Z T.out (deposit B r T u) := by
  funext t
  rcases t with ⟨i,z⟩
  rw [deposit_value,row_chain,map_add,map_smul,T.energy,held]
  rfl

end ClockNetwork.Reservoir
