import Formal.ClockPortPolyParity

/-!
In the physical two-level clock, shifting the origin by π reverses the coherences and leaves both populations invariant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}
abbrev Lab := Fin 2 × Fin 2
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}

def origin (s : Bool) := if s then (0:ℝ) else π

def cell (p t : ℝ) (s : Bool) (i j : Fin 2) :=
  spin (binary i * (origin s+t)) * ray (qubit p) i j *
    conj (spin (binary j * (origin s+t)))

def diag (p : ℝ) (i j : Fin 2) : ℂ := if i = j then weights p i else 0
def fringe (t : ℝ) (i j : Fin 2) :=
  if i = j then (0:ℂ) else spin (binary i * t) * conj (spin (binary j * t))

theorem diagonal (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (s : Bool) (i : Fin 2) :
    cell p t s i i = (weights p i:ℂ) := by
  rw [cell,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.mul_conj,
    qubit,OddFlip.norm (OddFlip.nonnegative h.1 h.2)]
  rw [mul_comm (spin _),mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ToneRead.unit]
  simp

theorem explicit (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (s : Bool) (i j : Fin 2) :
    cell p t s i j = diag p i j + (atSign p s:ℂ)*fringe t i j := by
  by_cases k : i=j
  · subst j
    simp [diagonal p h,diag,fringe]
  have z : spin 0 = 1 := by simp [spin,rotation]
  have w : spin π = -1 := by simp [spin,rotation]
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp [cell,ray,Matrix.vecMulVec_apply,qubit,vector,binary,weights,diag,fringe,atSign,
      origin,amplitude,ToneRead.add,z,w] at * <;> ring

end ClockNetwork.PortPoly
