import Formal.ClockTwinLaw

/-!
Compute the commutator with the same unmodified one-ring Hamiltonian
whose eigenvectors built the joint state. All matrix indices are full
physical clock configurations, including illegal words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
def leftAction (D : Twin (Basis n q)) (x y : Basis n q) := H (fun z => D z y) x
def rightAction (D : Twin (Basis n q)) (x y : Basis n q) :=
  conj (H (fun z => conj (D x z)) y)
def bracket (D : Twin (Basis n q)) (x y : Basis n q) :=
  leftAction D x y - rightAction D x y

theorem selfadjoint {X : Type} (g h : X → ℂ) (u : ℂ) (x y : X) :
    conj (state g h u x y) = state g h u y x := by
  simp only [state,projector,map_div₀,map_add,map_mul,map_ofNat,starRingEnd_self_apply]
  ring

theorem multiply (g h : Wave n q) (u : ℂ) (x y : Basis n q) :
    leftAction (state g h u) x y =
      ((conj (g y)+u*conj (h y))/2)*H g x +
      ((conj (h y)+conj u*conj (g y))/2)*H h x := by
  rw [leftAction,← linear]
  congr 2
  funext z
  simp only [state,projector]
  ring

theorem multiply_right (g h : Wave n q) (u : ℂ) (x y : Basis n q) :
    rightAction (state g h u) x y = conj (leftAction (state g h u) y x) := by
  simp only [rightAction,selfadjoint,leftAction]

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem generator (u : ℂ) (x y : Basis n q) :
    bracket (state (rest n q) (travel b n q) u) x y =
    (spacing n:ℂ) * (conj u * projector (travel b n q) (rest n q) x y -
      u * projector (rest n q) (travel b n q) x y)/2 := by
  rw [bracket,multiply_right,multiply,multiply,(stationary e).1,(traveling b e).1]
  simp only [map_div₀,map_mul,map_add,map_one,map_ofNat,starRingEnd_self_apply,projector,
    Pi.smul_apply,smul_eq_mul,Complex.conj_ofReal]
  ring

end ClockNetwork.Resonance
