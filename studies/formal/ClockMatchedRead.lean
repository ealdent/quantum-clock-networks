import Formal.ClockGuessBound

/-!
A meter tuned to one winding. It assigns the same positive phase
increment to the selected transition, and has zero response to the
other. Each branch yields a uniform first label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

def tuned (b : Bool) (e : (n:ZMod q) ≠ 0) : Dial n q := interferometer n (modes b e)

def gate (b k : Bool) (t : ZMod n) : ℂ := if b = k then phase false t else 0

variable (b k : Bool) (e : (n:ZMod q) ≠ 0) (t : ZMod n)

include e in
theorem split_modes :
    dot (travel b n q) (travel k n q) = if b = k then 1 else 0 := by
  by_cases p : b = k
  · rw [if_pos p,p,dot_self,(traveling k e).2,Complex.ofReal_one]
  rw [if_neg p,show k = !b from by cases b <;> cases k <;> simp_all]
  exact opposite b e

theorem tuned_low :
    (tuned b e).effect t (rest n q) (rest n q) = 1/(n:ℂ) := by
  change pairForm (modes b e) t (modes b e).g (modes b e).g = _
  rw [pairForm,dot_self,(modes b e).low,(modes b e).distinct,disjoint,Complex.ofReal_one]
  ring

theorem tuned_high :
    (tuned b e).effect t (travel k n q) (travel k n q) = 1/(n:ℂ) := by
  change pairForm (modes b e) t _ _ = _
  rw [pairForm,dot_self,(traveling k e).2,Complex.ofReal_one]
  have a : dot (modes b e).g (travel k n q) = 0 := orthogonal k e
  rw [a,← dual (modes b e).g (travel k n q),a,map_zero]
  ring

theorem tuned_cross :
    (tuned b e).effect t (rest n q) (travel k n q) = gate b k t / n := by
  change pairForm (modes b e) t (modes b e).g _ = _
  rw [pairForm,dot_self,(modes b e).low,(modes b e).distinct,Complex.ofReal_one,
    show dot (modes b e).g (travel k n q) = 0 from orthogonal k e]
  dsimp only [modes]
  rw [split_modes b k e,gate]
  split <;> ring

def selected (b k : Bool) (q : ℕ) (t : ZMod n) :=
  state (rest n q) (travel k n q) (gate b k t)

theorem tuned_post (x y : Basis n q) :
    (n:ℂ)*(tuned b e).post t (joint k n q) x y = selected b k q t x y := by
  rw [joint,Meter.shared,← Meter.adjoint _ _ (rest n q) (travel k n q),
    tuned_high,tuned_low,tuned_cross,map_div₀,map_natCast,selected,state]
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem tuned_hit :
    (tuned b e).outcome t (selected b k q t) =
      (1 + if b = k then 1 else 0)/(n:ℂ) := by
  rw [selected,Meter.qubit,← Meter.adjoint _ _ (rest n q) (travel k n q),
    tuned_high,tuned_low,tuned_cross,map_div₀,map_natCast,gate]
  split
  · linear_combination phase_norm false t/(n:ℂ)
  rw [map_zero]
  ring

end ClockNetwork.Resonance
