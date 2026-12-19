import Formal.ClockOffsetProgram

/-!
Three bits enable the two dials and the comparison.
All eight words belong to the physical space. Five are
allowed and three incur an explicit energy penalty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
abbrev Flags := Bool × Bool × Bool
abbrev Choice (d : ℕ) := ZMod d × ZMod d
abbrev Space (d : ℕ) (X : Type) := Choice d × Flags × Device d X
abbrev Source (d : ℕ) := ZMod d → ℂ
abbrev Policy (d : ℕ) := Choice d → ℂ

def start : Flags := (false,false,false)
def onlyA : Flags := (true,false,false)
def onlyB : Flags := (false,true,false)
def both : Flags := (true,true,false)
def stored : Flags := (true,true,true)

def valid (l : Flags) : Prop := l.2.2 = false ∨ (l.1 = true ∧ l.2.1 = true)
def lag (p : Choice d) (l : Flags) := (if l.1 then p.1 else 0) - (if l.2.1 then p.2 else 0)
def record (p : Choice d) (l : Flags) := if l.2.2 then p.1-p.2 else 0
def row (u : Space d X → ℂ) (p : Choice d) (l : Flags) (z : Device d X) := u (p,l,z)

variable (A B : Family (ZMod d) X) (p : Choice d) (l : Flags)

def answer := if valid l then signal A B (lag p l) (record p l) else 0
def encode (z : Policy d) (t : Space d X) :=
  amp 5 * z t.1 * answer A B t.1 t.2.1 t.2.2

theorem answer_mass : weight (answer A B p l) = if valid l then 1 else 0 := by
  rw [answer]
  split
  · exact signal_unit ..
  simp [weight]

theorem solution (z : Policy d) :
    row (encode A B z) p l = (amp 5*z p) • answer A B p l := rfl

theorem row_mass (z : Policy d) :
    weight (row (encode A B z) p l) =
      if valid l then Complex.normSq (z p) / 5 else 0 := by
  rw [solution]
  simp only [weight,Pi.smul_apply,smul_eq_mul,map_mul,amp_unit,← mul_sum]
  rw [show ∑ y, Complex.normSq (answer A B p l y) = _ from answer_mass A B p l]
  split <;> norm_num
  ring

omit [Fintype X] [NeZero d] in
theorem flags_sum {M : Type} [AddCommMonoid M] (f : Flags → M) :
    ∑ h, f h =
      f start + f onlyA + f onlyB + f both + f stored +
      f (false,false,true) + f (true,false,true) + f (false,true,true) := by
  simp only [Flags,Fintype.sum_prod_type,Fintype.sum_bool,start,onlyA,onlyB,both,stored]
  abel

end ClockNetwork.Offset
