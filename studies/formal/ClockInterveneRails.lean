import Formal.ClockInterveneExchange
import Formal.ClockInterveneSector

/-!
The same successful experiment with a different stationarity question.
Two sites have additive energies 0,1,1,2. Both local phase signs and the
balanced exchange conserve this energy. Even perfect response is compatible
with a stationary input for this Hamiltonian.
-/
noncomputable section
namespace ClockNetwork.Intervene.Rails
open scoped ComplexConjugate
open Complex Finset Sector

abbrev Site := Bool × Bool
abbrev Field := Site → ℂ

def energy (s : Site) : ℝ := (if s.1 then 1 else 0) + (if s.2 then 1 else 0)

def embed (x : Ket Unit) : Field := fun s => if s.1 = s.2 then 0 else x s.2 ()
def live (v : Field) : Ket Unit := fun b _ => v (!b, b)

def dm (v : Field) : Table Site := fun s t => v s * conj (v t)

theorem embed_state {x : Ket Unit} (h : Normal x) : State (dm (embed x)) := by
  refine ⟨?_,Unit,inferInstance,fun s _ => embed x s,by simp [dm]⟩
  simp [total, dm, Fintype.sum_prod_type, embed, mul_conj]
  unfold Normal prob mass at h
  rw [add_comm]
  simpa using congrArg Complex.ofReal h

theorem eigen (x : Ket Unit) (s : Site) : (energy s : ℂ) * embed x s = embed x s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [energy,embed]

theorem stationary_input (x : Ket Unit) : Invariant energy (dm (embed x)) := by
  intro i j h
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [energy, dm, embed] at *

/-- Separate phase plates. Neither command reads or writes the other site. -/
def plate (bit n : Bool) : ℂ := if bit && n then -1 else 1
def localSigns (a b : Bool) (v : Field) : Field :=
  fun s => plate a s.1 * plate b s.2 * v s

/-- Identity on vacuum and double occupation, same exchange on the two rails. -/
def couple (v : Field) : Field := fun s =>
  if s.1 = s.2 then v s else halfRoot * (v s + I * v (s.2,s.1))

def phase (u : ℝ → ℂ) (v : Field) : Field := fun s => u (energy s) * v s

def Conserves (f : Field → Field) := ∀ u v, f (phase u v) = phase u (f v)

theorem signs_conserve (a b : Bool) : Conserves (localSigns a b) := by
  intro u v
  funext s
  simp only [localSigns,phase]
  ring

theorem couple_conserves : Conserves couple := by
  intro u v
  funext s
  have w : energy (s.2,s.1) = energy s := add_comm _ _
  simp only [couple,phase,w]
  split <;> ring

def dot (v w : Field) := ∑ s, conj (v s) * w s

theorem split_dot (v w : Field) :
    dot v w = conj (v (false,false)) * w (false,false) +
      conj (v (true,true)) * w (true,true) + ip (live v) (live w) := by
  simp [dot, Fintype.sum_prod_type, ip, innerPart, live]
  ring

theorem signs_iso (a b : Bool) (v w : Field) :
    dot (localSigns a b v) (localSigns a b w) = dot v w := by
  refine sum_congr rfl fun s _ => ?_
  simp only [localSigns, plate]
  split_ifs <;> simp

theorem couple_live (v : Field) : live (couple v) = exchange (live v) := by
  funext b k
  cases b <;> rfl

theorem couple_iso (v w : Field) : dot (couple v) (couple w) = dot v w := by
  rw [split_dot, split_dot v w, couple_live, couple_live, exchange_iso]
  rfl

theorem local_rule (a b : Bool) (x : Ket Unit) :
    localSigns a b (embed x) = embed (commands a b x) := by
  funext s
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> cases a <;> cases b <;>
    simp [localSigns,plate,commands,embed]

theorem exact_link (x : Ket Unit) : couple (embed x) = embed (exchange x) := by
  funext s
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> rfl

def detector : Table Site :=
  fun s t => if s = t ∧ s.2 = true then 1 else 0

theorem detector_fixed : Invariant energy detector := by
  intro i j h
  have n : i ≠ j := fun e => h (e ▸ rfl)
  simp [detector,n]

theorem read (x : Ket Unit) : weight (dm (embed x)) detector = (prob x : ℂ) := by
  simp [weight, dm, detector, Fintype.sum_prod_type, embed,
    mul_conj, prob, mass]

/-- The four interventions test one and the same stationary preparation
and one fixed detector. Each full output is stationary under this additive
law as well. The exchange itself is a gate, not free evolution by this law. -/
theorem static_success (a b : Bool) :
    State (dm (embed launch)) ∧ Invariant energy (dm (embed launch)) ∧
    Invariant energy (dm (couple (localSigns a b (embed launch)))) ∧
    weight (dm (couple (localSigns a b (embed launch)))) detector =
      if a ^^ b then 1 else 0 := by
  rw [local_rule, exact_link, read]
  refine ⟨embed_state launch_normal, stationary_input _, stationary_input _, ?_⟩
  have h := response (splitter Unit) launch a b
  change prob (exchange (commands a b launch)) =
    if a ^^ b then prob (exchange (mark launch)) else prob (exchange launch) at h
  rw [h, launch_rates.1, launch_rates.2]
  split <;> simp

end ClockNetwork.Intervene.Rails
