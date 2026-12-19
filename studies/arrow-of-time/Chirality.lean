import Std

/-!
Two harmonics and a clock-free orientation test. Coordinates in
an arbitrary commutative ring, so the identities apply to real numbers.
The unit equations are only needed to identify a rotation. The file
does not derive expectations from a many-body quantum state.
-/
open Lean.Grind
namespace Resonance
variable {R : Type} [CommRing R]
structure Pair (R : Type) where
  x : R
  y : R

def mult (u v : Pair R) : Pair R := ⟨u.x*v.x-u.y*v.y, u.x*v.y+u.y*v.x⟩
def mirror (u : Pair R) : Pair R := ⟨u.x,-u.y⟩
def sq (u : Pair R) : R := u.x*u.x+u.y*u.y
def oriented (u v : Pair R) : R := u.y*v.x-u.x*v.y
def chi (a b c : Pair R) : R := oriented (mult a b) c

theorem factors (r a b : Pair R) :
    mult (mult r a) (mult r b) = mult (mult r r) (mult a b) := by
  simp [mult]; constructor <;> grind

theorem determinant (r a b : Pair R) :
    oriented (mult r a) (mult r b) = sq r * oriented a b := by
  simp [mult,oriented,sq]; grind

theorem square_norm (r : Pair R) : sq (mult r r) = sq r * sq r := by
  simp [sq,mult]; grind

theorem phase_invariant (r a b c : Pair R) (u : sq r = 1) :
    chi (mult r a) (mult r b) (mult (mult r r) c) = chi a b c := by
  unfold chi
  rw [factors, determinant, square_norm, u]
  grind

theorem odd (a b c : Pair R) :
    chi (mirror a) (mirror b) (mirror c) = -chi a b c := by
  simp [chi,oriented,mirror,mult]; grind

theorem obstruction (r a b c : Pair R) (h : chi a b c ≠ -chi a b c)
    (u : sq r = 1) :
    ¬(mult r a = mirror a ∧ mult r b = mirror b ∧
      mult (mult r r) c = mirror c) := by
  rintro ⟨h1,h2,h3⟩
  have q := phase_invariant r a b c u
  rw [h1,h2,h3,odd] at q
  exact h q.symm

theorem imaginary_branch (m : R) :
    chi ⟨0,m⟩ ⟨0,m⟩ ⟨0,m⟩ = m*m*m := by
  simp [chi,mult,oriented]; grind

/-- Actual basis action of a resonant exchange has equal free energy
on both sides even with an arbitrary spectator energy. -/
def level (b : Bool) : Nat := if b then 1 else 0
def energy (s : Nat) (a b c : Bool) : Nat := s + level a + level b + 2 * level c
def link (a b c : Bool) : Bool := (a == b) && (a != c)

theorem resonance_iff (s : Nat) (a b c : Bool) :
    energy s a b c = energy s (!a) (!b) (!c) ↔ link a b c = true := by
  cases a <;> cases b <;> cases c <;> simp [energy,level,link] <;> omega

#print axioms factors
#print axioms determinant
#print axioms square_norm
#print axioms phase_invariant
#print axioms odd
#print axioms obstruction
#print axioms imaginary_branch
#print axioms resonance_iff
end Resonance
