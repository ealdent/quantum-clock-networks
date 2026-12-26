import Formal.ClockReservoirBasis

/-!
A family of reference translations indexed by the
system's energy basis. Each translation deposits the
corresponding energy in a common larger space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Selection Witness
structure Shift (E : I → ℝ) (r : Reference Y) (Z : Type) [Fintype Z] where
  out : Operator Z
  herm : SymmetricOp out
  move : I → Offset.Map Y Z
  iso : ∀ i u, weight (move i u) = weight u
  energy : ∀ i u, move i (r.law u) + (E i:ℂ) • move i u = out (move i u)
  visibility : ℝ
  low : 0 ≤ visibility
  high : visibility ≤ 1
  overlap : ∀ i j, dot (move i r.state) (move j r.state) =
    if i = j then 1 else (visibility:ℂ)

variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
def rowIn (u : X × Y → ℂ) (i : I) (y : Y) := component B (fun x => u (x,y)) i
def deposit : Offset.Map (X × Y) (I × Z) where
  toFun u t := T.move t.1 (rowIn B u t.1) t.2
  map_add' u v := by
    funext t
    have w (i : I) : rowIn B (u+v) i = rowIn B u i + rowIn B v i := by
      funext y
      exact dot_add_r _ (fun x => u (x,y)) (fun x => v (x,y))
    simp only [w,map_add,Pi.add_apply]
  map_smul' a u := by
    funext t
    have w (i : I) : rowIn B (a • u) i = a • rowIn B u i := by
      funext y
      exact dot_scale_r _ (fun x => u (x,y)) a
    simp only [w,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

theorem deposit_value (u : X × Y → ℂ) (i : I) (z : Z) :
    deposit B r T u (i,z) = T.move i (rowIn B u i) z := rfl

theorem deposit_product (u : X → ℂ) (i : I) (z : Z) :
    deposit B r T (product u r.state) (i,z) =
      component B u i * T.move i r.state z := by
  have a : rowIn B (product u r.state) i = component B u i • r.state := by
    funext y
    have g : (fun x => product u r.state (x,y)) = r.state y • u := by
      funext x; exact mul_comm ..
    rw [rowIn,g,component,Family.coefficients,dot_scale_r,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  rw [deposit_value,a,map_smul,Pi.smul_apply,smul_eq_mul]

end ClockNetwork.Reservoir
