import Formal.ClockOverlapWeights
import Mathlib.Tactic.FinCases

/-! A stationary counterexample on the same full Hamiltonian.
The amplitudes at successive spatial failure locations are
2, -1, -1, 2, -1, -1 times any ground vector. -/
noncomputable section
namespace ClockNetwork.Overlap.Network.Six
open Finset Classical Resident
open Pair (Row)
open Resident.Ring (Legal Mask coords turn ahead back)
open Resident.Ring.Panel (shift)
open RingPair (instrument Admitted neighbour)

def pattern (i : Fin 6) : ℂ := if i.val % 3 = 0 then 2 else -1

theorem recurrence (i : Fin 6) :
    pattern (ahead i) + pattern (back i) = -pattern i := by
  fin_cases i <;> norm_num [ahead,back,pattern]

def factor (a : Mask 6) : ℂ := if h : Ring.Good a then pattern (Book.site ⟨a,h⟩) else 0

def mode (g : Row 6 → ℂ) (r : Row 6) := factor r.1.flags * g r

theorem factor_at (a : Legal 6) : factor a.val = pattern (Book.site a) :=
  dif_pos a.property

theorem pattern_eq {a : Mask 6} (p : Ring.Good a) :
    factor (turn a) + factor (turn.symm a) = -factor a := by
  let b : Legal 6 := ⟨a,p⟩
  have k : Book.site (shift.symm b) = back (Book.site b) := by
    have z := Book.location (shift.symm b)
    rw [Equiv.apply_symm_apply] at z
    rw [z,Ring.back_ahead]
  change factor (shift b).val + factor (shift.symm b).val = -factor b.val
  rw [factor_at,factor_at,factor_at,Book.location,k,recurrence]

variable {g : Row 6 → ℂ}

theorem standing (t : (instrument 6).energy g = 0) :
    (instrument 6).H (mode g) = (3/2 : ℂ) • mode g := by
  obtain ⟨p,z⟩ := (RingPair.all_ground (by decide) g).mp t
  obtain ⟨_,l,r⟩ := RingPair.fixed_wave (by decide) z p
  funext x
  by_cases a : Admitted x
  · have b := congrFun l x
    have c := congrFun r x
    simp only [Function.comp_apply] at b c
    rw [restricted _ a,Pi.smul_apply,smul_eq_mul]
    change g ((RingPair.both turn).symm x) = g x at c
    simp only [mode,b,c]
    change (2 * (factor x.1.flags * g x) - factor (turn x.1.flags) * g x -
      factor (turn.symm x.1.flags) * g x)/2 = _
    rw [sub_sub,← add_mul,pattern_eq a.1]
    ring
  · have u : Supported (mode g) := fun y d => by rw [mode,p y d,mul_zero]
    rw [outside u a,Pi.smul_apply,smul_eq_mul,u x a,mul_zero]

theorem row_weight (g : Row 6 → ℂ) (i j : Legal 6) :
    flags (mode g) i j = Complex.normSq (pattern (Book.site i)) * flags g i j := by
  unfold flags
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split
  · rename_i e
    rw [mode,e.1,factor_at,map_mul]
  · simp

end ClockNetwork.Overlap.Network.Six
