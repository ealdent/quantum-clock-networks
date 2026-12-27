import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A two-tick clock in the switch of van der Lugt, Barrett and Chiribella.
The tick advances BETWEEN the two visits in both routes. Only lab 1 writes.
The branch computation below is a computational-basis isometry on the prepared
subspace. The two branches remain orthogonal because the route qubit survives.
-/
noncomputable section
namespace ClockNetwork.OrderEcho

inductive Arm where
  | bypass | keep | partialUndo | undo
  deriving DecidableEq

open Arm

/-- (Clock, memory, witness). The witness interacts only with the memory. -/
abbrev Tag := Bool × Bool × Bool

def copyTick (t : Tag) : Tag := (t.1, t.1 ^^ t.2.1, t.2.2)
def copyMemory (t : Tag) : Tag := (t.1, t.2.1, t.2.1 ^^ t.2.2)
def advance (t : Tag) : Tag := (!t.1, t.2)

def write (a : Arm) (t : Tag) := match a with
  | bypass => t
  | _ => copyMemory (copyTick t)

def finish (a : Arm) (t : Tag) := match a with
  | bypass | keep => t
  | partialUndo => copyTick t
  | undo => copyTick (copyMemory t)

theorem inverse_on_all_inputs (t : Tag) : finish undo (write undo t) = t := by
  obtain ⟨c,m,w⟩ := t
  cases c <;> cases m <;> cases w <;> rfl

/-- The second visit sees the advanced clock. False routes lab 1 first. -/
def arrival (d : Bool) : Tag :=
  if d then advance (false,false,false) else (false,false,false)

def output (a : Arm) (d : Bool) : Tag :=
  let t := finish a (write a (arrival d))
  if d then t else advance t

theorem readable (a : Arm) (ha : a ≠ bypass) (d : Bool) :
    write a (arrival d) = (d,d,d) := by
  cases a <;> cases d <;> first | rfl | contradiction

theorem endpoint (d : Bool) :
    output bypass d = (true,false,false) ∧ output keep d = (true,d,d) ∧
    output partialUndo d = (true,false,d) ∧ output undo d = output bypass d := by
  cases d <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Trace out a basis tag. p mixes the identity with pinching the written
memory. The coefficients multiply entire route blocks, including spectators. -/
def factor (a : Arm) (p : ℝ) (i j : Bool) : ℝ :=
  if output a i = output a j then
    if (write a (arrival i)).2.1 = (write a (arrival j)).2.1 then 1 else 1-p
  else 0

def visibility (a : Arm) (p : ℝ) : ℝ := match a with
  | bypass => 1
  | keep | partialUndo => 0
  | undo => 1-p

theorem trace_rule (a : Arm) (p : ℝ) (i j : Bool) :
    factor a p i j = if i = j then 1 else visibility a p := by
  cases a <;> cases i <;> cases j <;> rfl

/-- Unread pinching and a phase lottery give identical density matrices,
even for input entangled with an arbitrary other system. -/
def sign (d : Bool) : ℝ := if d then -1 else 1

theorem phase_lottery {I : Type*} (ρ : Bool × I → Bool × I → ℂ) (p : ℝ) :
    (fun i j => (if i.1 = j.1 then (1:ℂ) else 1-p) * ρ i j) =
    (fun i j => (1-(p:ℂ)/2) * ρ i j + (p:ℂ)/2 *
      ((sign i.1:ℂ) * ρ i j * (sign j.1:ℂ))) := by
  funext ⟨i,k⟩ ⟨j,l⟩
  cases i <;> cases j <;> simp [sign] <;> ring

/-- Even a test of both memories after reversal has the same input as a
pre-existing dephased source if the pinching was complete. -/
theorem after_undo (p : ℝ) (i j : Bool) :
    (output undo i, output undo j, factor undo p i j) =
    (output bypass i, output bypass j, if i = j then 1 else 1-p) := by
  rw [(endpoint i).2.2.2, (endpoint j).2.2.2, trace_rule]
  rfl

/-- The target and two lab registers, initialized to (0,x₁,x₂).
Each visit swaps the target with that lab's register. -/
abbrev Payload := Bool × Bool × Bool

def firstLab (t : Payload) : Payload := (t.2.1,t.1,t.2.2)
def secondLab (t : Payload) : Payload := (t.2.2,t.2.1,t.1)
def route (d x₁ x₂ : Bool) : Payload :=
  let t := (false,x₁,x₂)
  if d then firstLab (secondLab t) else secondLab (firstLab t)

theorem messages (x₁ x₂ : Bool) :
    route false x₁ x₂ = (x₂,false,x₁) ∧ route true x₁ x₂ = (x₁,x₂,false) :=
  ⟨rfl,rfl⟩

/-- Matrix entries of (I + (-1)^out (rZ + sX))/2. -/
def effect (r s : ℝ) (out i j : Bool) : ℝ :=
  if i = j then (1 + sign out * sign i * r)/2 else sign out * s/2

theorem projective (r s : ℝ) (h : r^2+s^2=1) (b i j : Bool) :
    effect r s b i false * effect r s b false j +
    effect r s b i true * effect r s b true j = effect r s b i j := by
  cases b <;> cases i <;> cases j <;> simp [effect, sign] <;> nlinarith

theorem complete (r s : ℝ) (i j : Bool) :
    effect r s false i j + effect r s true i j = if i=j then 1 else 0 := by
  unfold effect
  cases i <;> cases j <;> simp [sign] <;> ring

/-- After tracing out target and clock hardware, with lab reports tested
by the event f. Sum all four entries of the initial Bell density matrix. -/
def probability (v r s : ℝ) (x₁ x₂ y z b c : Bool) (f : Bool × Bool → Bool) : ℝ :=
  let term := fun i j =>
    if route i x₁ x₂ = route j x₁ x₂ ∧ f (route i x₁ x₂).2 = true then
      (if i = j then 1 else v) / 2 *
        (if y then effect 0 1 b i j else effect 1 0 b i j) *
        effect r (sign z*s) c i j
    else 0
  term false false + term false true + term true false + term true true

/-- With Bob measuring Z, every selected message arrives. The unselected
report and target are traced out. Holds for each setting, including z. -/
theorem message_mass (v r s : ℝ) (x₁ x₂ z b : Bool) :
    let f := fun a : Bool × Bool => if b then a.1 == x₂ else a.2 == x₁
    probability v r s x₁ x₂ false z b false f +
      probability v r s x₁ x₂ false z b true f = 1/2 := by
  cases b <;> simp [probability, route, firstLab, secondLab, effect, sign] <;> ring

/-- A CHSH win summed over Bob's two possible answers. -/
def win (v r s : ℝ) (y z : Bool) : ℝ :=
  probability v r s false false y z false (y && z) (fun _ => true) +
  probability v r s false false y z true (!(y && z)) (fun _ => true)

theorem win_rate (v r s : ℝ) (y z : Bool) :
    win v r s y z = (1 + if y then v*s else r)/2 := by
  cases y <;> cases z <;>
    norm_num [win, probability, route, firstLab, secondLab, effect, sign] <;> ring

def score (v r s : ℝ) := 1 + (win v r s false false + win v r s false true +
    win v r s true false + win v r s true true)/4

theorem prediction (v r s : ℝ) :
    score v r s = 3/2 + (r + v*s)/4 := by
  simp [score, win_rate]
  ring

end ClockNetwork.OrderEcho
