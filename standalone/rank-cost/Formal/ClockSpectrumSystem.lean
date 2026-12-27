import Formal.ClockSpectrumSecular

/-!
In chronological order the legal block has a diamond with a single
last edge. The other three coordinates have strictly diagonal laws.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

open Universal

theorem flags_all (P : Flags → Prop) :
    (∀ l, P l) ↔ P Offset.start ∧ P onlyA ∧ P onlyB ∧ P both ∧ P stored ∧
      P (false,false,true) ∧ P (true,false,true) ∧ P (false,true,true) := by
  refine ⟨fun h => ⟨h _,h _,h _,h _,h _,h _,h _,h _⟩,?_⟩
  rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨_|_,_|_,_|_⟩ <;> assumption

def legal (a b r t : ℝ) (f : Flags → ℂ) :=
  rows (t-2-a-b-r) (t-2-b) (t-2-a) (t-3) (t-1)
    (f Offset.start) (f onlyA) (f onlyB) (f both) (f stored)

def extra (a b t : ℝ) (f : Flags → ℂ) :=
  (t-1-(a:ℂ)-b)*f (false,false,true)=0 ∧
  (t-1-(b:ℂ))*f (true,false,true)=0 ∧
  (t-1-(a:ℂ))*f (false,true,true)=0

theorem system (a b r t : ℝ) (f : Flags → ℂ) :
    Solves a b r t f ↔ legal a b r t f ∧ extra a b t f := by
  rw [Solves,flags_all,legal,rows,extra]
  simp [reduce,penalty,toll,charge,Offset.ready,valid,graphForm,
    Universal.difference,Offset.start,onlyA,onlyB,both,stored,smul_eq_mul]
  simp only [and_assoc]
  repeat' apply and_congr
  all_goals
    try apply or_congr_left
    constructor
    · intro h
      linear_combination -h
    intro h
    linear_combination -h

end ClockNetwork.Spectrum
