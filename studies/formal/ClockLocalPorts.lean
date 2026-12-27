import Formal.ClockOrderModel
import Mathlib.Analysis.Complex.Basic

/-! Two copies of one lab module with a local switch. A branch of each
Hadamard is expanded at its contact. The swaps and controlled flips are
permutations, even on inputs outside the ready subspace. -/
noncomputable section
namespace ClockNetwork.LocalPorts
open OrderEcho

/-- Carries the target and the clock, the two input slots, and the two
record bits at lab 1. The two coin wires are treated separately. -/
abbrev Bits := Payload × Tag

inductive Contact where
  | exchange1 | exchange2 | readClock | copy | reverseCopy | tick | idle
  | chooseQ | chooseK
  deriving DecidableEq

open Contact

/-- A branch label q,k is used only downstream of its respective coin.
At each coin the *other* six bits pass undisturbed. -/
def gate (q k : Bool) (g : Contact) (x : Bits) : Bits :=
  match g with
  | exchange1 => (firstLab x.1,x.2)
  | exchange2 => (secondLab x.1,x.2)
  | readClock => (x.1,copyTick x.2)
  | copy => (x.1,copyMemory x.2)
  | reverseCopy => if q then (x.1,copyMemory x.2) else x
  | tick => if k then (x.1,advance x.2) else x
  | _ => x

theorem reciprocal (q k : Bool) (g : Contact) :
    Function.Involutive (gate q k g) := by
  rintro ⟨p,c,m,w⟩
  cases g <;> simp [gate, firstLab, secondLab, copyTick, copyMemory, advance]
  all_goals split_ifs <;> cases m <;> cases c <;> cases w <;> rfl

/-- A disabled record module still occupies six links. -/
def visit (second : Bool) : List Contact :=
  if second then [exchange2,idle,idle,idle,idle,idle]
  else [exchange1,readClock,copy,chooseQ,reverseCopy,readClock]

def ports (d : Bool) : List Contact :=
  visit d ++ [chooseK,tick] ++ visit (!d)

theorem matched (d : Bool) :
    (ports d).length = 14 ∧ (ports d).count chooseQ = 1 ∧ (ports d).count chooseK = 1 := by
  cases d <;> decide

def run (q k : Bool) (l : List Contact) (x : Bits) :=
  l.foldl (fun y g => gate q k g y) x

/-- No local Hadamard has to be triggered by an outside pulse. These
commutations allow expansion of the two coin amplitudes independently. -/
theorem dependencies (q k q' k' d : Bool) (x : Bits) :
    run q k (visit d) x = run q k' (visit d) x ∧
    run q k [chooseK,tick] x = run q' k [chooseK,tick] x ∧
    run q k [exchange1,readClock,copy] x =
      run q' k' [exchange1,readClock,copy] x := by
  cases d <;> exact ⟨rfl,rfl,rfl⟩

def result (q k d x₁ x₂ : Bool) :=
  run q k (ports d) ((false,x₁,x₂),false,false,false)

theorem output_law (q k d x₁ x₂ : Bool) :
    result q k d x₁ x₂ =
      (route d x₁ x₂,k,false,(k && d && !q)) := by
  cases d <;> cases k <;> cases q <;> rfl

theorem retained (k d x₁ x₂ : Bool) :
    (result false k d x₁ x₂).2.2.2 = (k && d) ∧
    (result true k d x₁ x₂).2.2.2 = false := by
  simp [output_law]

/-- The overlap of the unused basis records between the two routes.
The two coin outcomes are retained on orthogonal wires. -/
def coherent (q k : Bool) : ℝ :=
  if (result q k false false false).2 = (result q k true false false).2 then 1 else 0

theorem tag (q k i j x₁ x₂ : Bool) :
    (if (result q k i x₁ x₂).2 = (result q k j x₁ x₂).2 then (1:ℝ) else 0) =
    if i = j then 1 else coherent q k := by
  cases q <;> cases k <;> cases i <;> cases j <;> rfl

def coin (a b : ℂ) (q : Bool) : ℂ :=
  (if q then a-b else a+b) / (Real.sqrt 2 : ℂ)

theorem coin_inverse (a b : ℂ) (q : Bool) :
    coin (coin a b false) (coin a b true) q = if q then b else a := by
  have hp : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  cases q <;> norm_num [coin] <;> field_simp <;> rw [h] <;> ring

def weight (a b : ℂ) (q : Bool) : ℝ := ‖coin a b q‖^2

theorem weights (a b : ℂ) : weight a b false + weight a b true = ‖a‖^2 + ‖b‖^2 := by
  simp [weight, coin, div_pow, sq_abs, Real.sq_sqrt,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem fair (k : Bool) : weight 1 0 k = 1/2 := by
  cases k <;> norm_num [weight, coin, norm_div, div_pow, sq_abs, Real.sq_sqrt]

/-- Flip only the local relative sign. No change to either basis population. -/
theorem local_phase (a : ℂ) (ha : ‖a‖^2=1/2) :
    weight a a true = 0 ∧ weight a (-a) true = 1 ∧ ‖-a‖^2 = ‖a‖^2 := by
  have h := weights a (-a)
  have hz : weight a (-a) false = 0 := by simp [weight, coin]
  rw [hz, norm_neg, ha] at h
  exact ⟨by simp [weight, coin], by linarith, by rw [norm_neg]⟩

/-- Same decoder on every link. The stationary symbol at that link
is preserved. H contacts are expanded using coin above. -/
def decode (q k : Bool) (x : Contact × Bits) := (x.1, gate q k x.1 x.2)

theorem programmable (q k : Bool) : Function.Involutive (decode q k) :=
  fun ⟨g,x⟩ => Prod.ext rfl (reciprocal q k g x)

/-- Station 1 can only see the carrier, its own input, memories and q.
Changing the other registers simply passes the new values through. -/
theorem station_one {g : Contact} (hg : g ∈ visit false)
    (q k k' t a b b' : Bool) (z : Tag) :
    let out := gate q k g ((t,a,b),z)
    gate q k' g ((t,a,b'),z) = ((out.1.1,out.1.2.1,b'),out.2) := by
  cases g <;> simp [visit] at hg
  all_goals cases q <;> rfl

theorem station_two {g : Contact} (hg : g ∈ visit true)
    (q k q' k' t a a' b : Bool) (z z' : Tag) :
    let out := gate q k g ((t,a,b),z)
    gate q' k' g ((t,a',b),z') = ((out.1.1,a',out.1.2.2),z') := by
  cases g <;> simp [visit] at hg
  all_goals rfl

/-- Optionally read a resident command r at the fourth contact itself.
The forward coin is H Z^r, so on the return use Z^r H. -/
def signBit (r : Bool) (b : ℂ) := if r then -b else b

theorem command (r : Bool) (a : ℂ) (ha : ‖a‖^2=1/2) :
    weight a (signBit r a) true = if r then 1 else 0 := by
  obtain ⟨lo,hi,_⟩ := local_phase a ha
  cases r <;> assumption

theorem undo_command (r : Bool) (a b : ℂ) :
    let v := coin a (signBit r b)
    (coin (v false) (v true) false, signBit r (coin (v false) (v true) true)) = (a,b) := by
  dsimp only
  rw [coin_inverse, coin_inverse]
  cases r <;> simp [signBit]

end ClockNetwork.LocalPorts
