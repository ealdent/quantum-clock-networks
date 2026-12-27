import Formal.ClockOffsetTensor

/-!
If the input and output Hamiltonians intertwine with a
test map, its squared penalty conserves the input energy.
A separate register with zero Hamiltonian can be added.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Witness
theorem gram_commutes (T : Map D R) (F : Operator D) (G : Operator R)
    (f : SymmetricOp F) (g : SymmetricOp G) (h : ∀ u, T (F u) = G (T u)) :
    Commute (gram T) F := by
  apply LinearMap.ext
  intro u
  funext x
  have w : dot (Meter.ket x) (gram T (F u)) = dot (Meter.ket x) (F (gram T u)) := by
    rw [f,form,form,h,h,g]
  simpa [dot,Meter.ket] using w

def hold (D R : Type) [Fintype D] [Fintype R] (G : Operator R) : Operator (D × R) :=
  joined 0 G

theorem hold_sym (G : Operator R) (g : SymmetricOp G) : SymmetricOp (hold D R G) :=
  joined_sym _ _ zero_sym g

theorem held (G : Operator R) (v : D × R → ℂ) (p : D × R) :
    hold D R G v p = G (fun x => v (p.1,x)) p.2 := by
  change (0:ℂ) + _ = _
  rw [zero_add]

omit [Fintype D] [Fintype R] in
theorem left_op (G : Operator D) (v : D × R → ℂ) (p : D × R) :
    joined G 0 v p = G (fun x => v (x,p.2)) p.1 := by
  change _ + (0:ℂ) = _
  rw [add_zero]

end ClockNetwork.Offset
