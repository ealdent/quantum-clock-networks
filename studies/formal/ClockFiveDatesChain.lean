import Formal.ClockFiveDatesExpansion

/-!
Eight of the nine matrix elements in the neutral branch vanish by four short-lag zeros. The survivor is a single five-cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

structure Sparse (r : Fin 5 → X → ℂ) : Prop where
  a : dot (r 0) (r 3) = 0
  b : dot (r 1) (r 3) = 0
  c : dot (r 4) (r 2) = 0
  d : dot (r 4) (r 1) = 0

def triangle (r : Fin 5 → X → ℂ) :=
  dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 0)

def chain (r : Fin 5 → X → ℂ) :=
  dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 3) *
    dot (r 3) (r 4) * dot (r 4) (r 0)

theorem distinct (p : Sparse r) :
    bonus (initial X) (follow X) (tensor r) = chain r / 9 := by
  have h (s : Fin 5 → X → ℂ) (e : s 3 = r 3) :
      middle (rotated r) s = 0 ∧ middle (rotated (rotated r)) s = 0 := by
    have j : rotated r 2 = r 0 := rfl
    have k : rotated (rotated r) 2 = r 1 := rfl
    simp only [middle,e,j,k,p.a,p.b,mul_zero,zero_mul,and_self]
  have q := h r rfl
  have u := h (rotated r) rfl
  have v := h (rotated (rotated r)) rfl
  have l : middle r r = 0 := by rw [middle,p.c,mul_zero]
  have m : middle r (rotated (rotated r)) = 0 := by
    rw [middle,show rotated (rotated r) 2 = r 1 from rfl,p.d,mul_zero]
  rw [expand]
  simp only [action,middle_value,q.1,q.2,u.1,u.2,v.1,v.2,l,m,zero_add,add_zero]
  rfl

theorem reflected (p : Sparse r) (v : Mirror r s) : Sparse s := by
  constructor <;> rw [v] <;> simp only [p.a,p.b,p.c,p.d,map_zero]

theorem chain_reflected (v : Mirror r s) :
    triangle s = conj (triangle r) ∧ chain s = conj (chain r) := by
  simp only [triangle,chain,v _ _,map_mul,and_self]

end ClockNetwork.FiveDates
