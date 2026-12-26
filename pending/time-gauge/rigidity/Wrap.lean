import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/- A clock with N equally spaced energy levels 0, …, N - 1 and a system
   whose levels lie among the same numbers. A pair (j, n) is a clock
   level and a system level. The dial is the basis in which the map
   j ↦ j + 1 on clock levels is diagonal, so a matrix built from that map
   and from system operators acts separately at each reading. -/
namespace Wrap
variable {N : ℕ} [NeZero N]

/-- The frame that raises the clock level by the system level. It is a
    change of description at each reading of the dial. -/
def raise : Fin N × Fin N ≃ Fin N × Fin N where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    change (a + b - b, b) = (a, b)
    rw [add_sub_cancel_right]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    change (a - b + b, b) = (a, b)
    rw [sub_add_cancel]

omit [NeZero N] in
/-- **A finite clock wraps around.** Subtracting the system level from
    the clock level, around the circle of N levels, is ordinary
    subtraction plus N on the pairs whose clock level is the smaller. -/
theorem wrap (j n : Fin N) :
    (((j - n : Fin N) : ℕ) : ℤ) = (j : ℤ) - (n : ℤ) + if (j : ℕ) < (n : ℕ) then (N : ℤ) else 0 := by
  have hj := j.isLt
  have hn := n.isLt
  rw [Fin.coe_sub]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have e : N - (n : ℕ) + (j : ℕ) = ((j : ℕ) - (n : ℕ)) + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The frozen constraint in the raised frame.** The constraint that
    counts the clock level alone becomes clock level minus system level,
    plus N on the pairs that wrapped. -/
theorem raised (p : Fin N × Fin N) :
    ((((raise.symm p).1 : Fin N) : ℕ) : ℤ) =
      (p.1 : ℤ) - (p.2 : ℤ) + if (p.1 : ℕ) < (p.2 : ℕ) then (N : ℤ) else 0 :=
  wrap p.1 p.2

omit [NeZero N] in
/-- The raised constraint and the free one, clock level minus system
    level, vanish on the same pairs. The two have the same physical
    vectors. -/
theorem same_physical (p : Fin N × Fin N) :
    ((p.1 : ℤ) - (p.2 : ℤ) + if (p.1 : ℕ) < (p.2 : ℕ) then (N : ℤ) else 0) = 0 ↔
      (p.1 : ℤ) - (p.2 : ℤ) = 0 := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  split_ifs with h <;> omega

omit [NeZero N] in
/-- The two constraints differ, and the raised one is not free, as soon
    as some clock level lies below some system level. -/
theorem differs (p : Fin N × Fin N) (h : (p.1 : ℕ) < (p.2 : ℕ)) :
    ((p.1 : ℤ) - (p.2 : ℤ) + if (p.1 : ℕ) < (p.2 : ℕ) then (N : ℤ) else 0) -
      ((p.1 : ℤ) - (p.2 : ℤ)) = N := by
  rw [if_pos h]; omega

#print axioms wrap
#print axioms raised
#print axioms same_physical
#print axioms differs
end Wrap
