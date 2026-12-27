import Formal.ClockUniversalAncilla

/-!
Project onto a chosen dial pair. This operation respects
the common tests and the free dynamics on the entire
space, including the three invalid words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable {D : Type} [Fintype D] (p : Choice d)
def readDial (D : Type) : Operator (Choice d × D) where
  toFun u t := if t.1=p then u t else 0
  map_add' u v := by funext t;by_cases h : t.1=p <;> simp [h]
  map_smul' c u := by funext t;by_cases h : t.1=p <;> simp [h]

theorem dial_herm : SymmetricOp (readDial p D) := by
  intro v w
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.1=p <;> simp [readDial,h]

theorem dial_common (A B : Family (ZMod d) X) :
    Commute (gram (tests A B)) (readDial p _) := by
  apply gram_commutes _ _ (readDial p _) (dial_herm _) (dial_herm _)
  intro u
  funext t
  let c := if t.1=p then (1:ℂ) else 0
  have h : row (readDial p _ u) t.1 = c • row u t.1 := by
    funext l k
    simp [row,readDial,c,ite_mul]
  change residual A B t.1 _ _ _ = _
  rw [h,scaled]
  simp [readDial,c,tests,ite_mul]

theorem dial_free (F : Operator (Device d X)) :
    Commute (liftDevice F) (readDial p _) := by
  apply LinearMap.ext
  intro u
  funext t
  rcases t with ⟨q,l,z⟩
  have g : row (readDial p _ u) q l = if q=p then row u q l else 0 := by
    funext j
    simp only [row,readDial,LinearMap.coe_mk,AddHom.coe_mk]
    split <;> rfl
  change row (liftDevice F (readDial p _ u)) q l z = if q=p then row (liftDevice F u) q l z else 0
  rw [Offset.slice,g,Offset.slice]
  split <;> simp

end ClockNetwork.Universal
