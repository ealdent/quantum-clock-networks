import Formal.ClockOffsetHamiltonian

/-!
Allow either, both or neither of the settings to be
specified. These filters preserve every common zero.
Their action agrees with replacing exactly the selected pins.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

abbrev Mask (d : ℕ) := Option (ZMod d)

def matchLabel (a : Mask d) (x : ZMod d) : Prop := ∀ y, a = some y → x = y
def pick (φ : Source d) : Mask d → Source d
  | none => φ
  | some x => Meter.ket x

def coeff (φ : Source d) : Mask d → ℂ
  | none => 1
  | some x => φ x

def filtered (a b : Mask d) (u : Space d X → ℂ) (t : Space d X) :=
  if matchLabel a t.1.1 ∧ matchLabel b t.1.2 then u t else 0

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (a b : Mask d)

theorem picked (h : weight φ = 1) : weight (pick φ a) = 1 := by
  cases a
  · exact h
  next x =>
    rw [pick,weight,sum_eq_single x]
    · simp [Meter.ket]
    · exact fun j _ h => by simp [Meter.ket,Ne.symm h]
    simp

omit [NeZero d] in
theorem selected (x : ZMod d) :
    coeff φ a * pick φ a x = if matchLabel a x then φ x else 0 := by
  cases a with
  | none => simp [coeff,pick,matchLabel]
  | some y =>
    by_cases h : x=y
    · subst y;simp [coeff,pick,matchLabel,Meter.ket]
    simp [coeff,pick,matchLabel,Meter.ket,h,Ne.symm h]

theorem masks_close {u : Space d X → ℂ} (h : Common A B u) :
    Common A B (filtered a b u) := by
  intro p r
  let c : ℂ := if matchLabel a p.1 ∧ matchLabel b p.2 then 1 else 0
  have e : row (filtered a b u) p = c • row u p := by
    funext l k
    simp [row,filtered,c,ite_mul]
  rw [e,scaled,h p r,smul_zero]

theorem replacement :
    filtered a b (prepare A B φ ψ) =
      (coeff φ a * coeff ψ b) • prepare A B (pick φ a) (pick ψ b) := by
  funext t
  change (if matchLabel a t.1.1 ∧ matchLabel b t.1.2 then
    amp 5 * (φ t.1.1 * ψ t.1.2) * answer A B t.1 t.2.1 t.2.2 else 0) =
    (coeff φ a * coeff ψ b) * (amp 5 * (pick φ a t.1.1 * pick ψ b t.1.2) *
      answer A B t.1 t.2.1 t.2.2)
  rw [show ∀ v u w x y z : ℂ, (v*u)*(w*(x*y)*z) = w*((v*x)*(u*y))*z by
    intros;ring,selected,selected]
  by_cases x : matchLabel a t.1.1 <;> by_cases y : matchLabel b t.1.2 <;> simp [x,y]

end ClockNetwork.Offset
