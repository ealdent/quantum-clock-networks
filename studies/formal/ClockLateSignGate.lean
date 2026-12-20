import Formal.ClockSignWindowStart

/-!
Build a unitary scattering step on two selected modes. Orthogonality of the columns verifies the whole operator, including all spectators.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}

def ket (i : X) (j : X) : ℂ := if j=i then 1 else 0

theorem value (i : X) (x : X → ℂ) : dot (ket i) x = x i := by
  simp [dot,ket]

theorem basis (i j : X) : dot (ket i) (ket j) = if i=j then 1 else 0 :=
  value ..

def mode (u v : X) (a b : ℝ) (z : ℂ) (i : X) :=
  if i=u then (a:ℂ) • ket u + (b:ℂ) • ket v
  else if i=v then z • ((b:ℂ) • ket u - (a:ℂ) • ket v)
  else ket i

def gate (u v : X) (a b : ℝ) (z : ℂ) : Mat X := fun i j => mode u v a b z j i

theorem column (u v : X) (a b : ℝ) (z : ℂ) (i : X) :
    (gate u v a b z) *ᵥ ket i = mode u v a b z i := by
  funext j
  simp [Matrix.mulVec,dotProduct,ket,gate]

theorem dot_plus (x y z : X → ℂ) :
    dot (x+y) z = dot x z + dot y z := by
  rw [← dual,dot_add_r,map_add,dual,dual]

theorem orthogonal {u v : X} (d : u ≠ v) (h : a^2+b^2=1)
    (k : Complex.normSq z = 1) (i j : X) :
    dot (mode u v a b z i) (mode u v a b z j) = if i=j then 1 else 0 := by
  have e : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  have w : conj z*z=1 := by rw [← Complex.normSq_eq_conj_mul_self,k,Complex.ofReal_one]
  unfold mode
  split_ifs <;> subst_vars <;>
    simp only [dot_plus,dot_add_r,dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,
      basis,Complex.conj_ofReal] <;> simp_all [@eq_comm X]
  all_goals first | ring1 | right; ring1 | linear_combination e | linear_combination w + conj z * z * e

theorem unitary_gate {u v : X} (d : u ≠ v) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    BasisChange (gate u v a b z) := by
  ext i j
  rw [Matrix.one_apply]
  exact orthogonal d h k i j

end ClockNetwork.LateSign
