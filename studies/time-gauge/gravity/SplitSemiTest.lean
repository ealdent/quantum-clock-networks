import SplitSemiLie
import SplitSemiEval
import SplitRepeatVacuum

/-! # Products and brackets of single lattice monomials -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)

inductive Test (n : ℕ) where
  | word (l : List (Addr n Slot))
  | pair (u v : Test n)
  | mul (u v : Test n)

variable {n : ℕ}

namespace Test

def level : Test n → ℕ
  | .word l => l.length
  | .pair u v | .mul u v => max u.level v.level + 1

def symbol : Test n → Config n Slot → ℝ
  | .word l => fun x => mono x l
  | .pair u v => poisson u.symbol v.symbol
  | .mul u v => u.symbol * v.symbol

def D (d : ℝ) (X Y : End) : End :=
  (((d^2:ℝ):ℂ)⁻¹ * -Complex.I) • (X * Y - Y * X)

def value : Test n → ℝ → Config n Slot → End
  | .word l, d, x => (displaced (Fock n) x d).W l
  | .pair u v, d, x => D d (u.value d x) (v.value d x)
  | .mul u v, d, x => u.value d x * v.value d x

def error (t : Test n) (d : ℝ) (x : Config n Slot) (v : CellPoly) :=
  ‖Finite.embed (t.value d x v) - (t.symbol x:ℂ) • Finite.embed v‖

theorem smooth (t : Test n) : Smooth t.symbol := by
  induction t with
  | word l => exact Smooth.word l
  | pair _ _ a b => exact a.poisson b
  | mul _ _ a b => exact a.mul b

end Test

#print axioms Test.level
#print axioms Test.symbol
#print axioms Test.value
#print axioms Test.smooth
#print axioms Test.error

end ADM.Split.Semi
