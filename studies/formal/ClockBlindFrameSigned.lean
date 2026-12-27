import Formal.ClockBlindFrameTurn

/-!
Express the detector contrast in a common centered frame. Take the difference odd in time and population. Every winning physical reader gives one matrix that passes all these sign tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I X : Type} [Fintype I] [Fintype X]
variable {U V W : Mat X} {L : X → ℝ} {A B : Mat (I → X)} {M : Operator (I → Lab)}
variable {p t a : ℝ} {d : I → ℝ}
local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)
variable {Y : Mat Lab} {R D : Mat (I → Lab)}
open OddFlip (weights binary)
open ToneRead (spin)
open PortPoly (amplitude)
open OddProbe (slots)
variable {i j : Fin 2} {s : Fin 3}

def mid (s : Fin 3) (t : ℝ) := -t + slots t s

def localEntry (s : Fin 3) (p t : ℝ) : Mat Lab :=
  fun x y => if x.1=x.2 ∧ y.1=y.2 then rotated p (mid s t) x.1 y.1 else 0

def data (l : I → Fin 3) (p t : ℝ) := fun i => localEntry (l i) p t

def antisym (f : ℝ → ℝ → ℝ) (p t : ℝ) :=
  f p t - f p (-t) - (f (1-p) t - f (1-p) (-t))

def signal (R : Mat (I → Lab)) (l : I → Fin 3) :=
  antisym (fun p t => value R (data l p t))

theorem negative (s : Fin 3) (t : ℝ) : mid s (-t) = t + -slots t s := by
  fin_cases s <;> simp [mid,OddProbe.slots]

omit [Fintype I] in
theorem view (l : I → Fin 3) (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    ShellSign.inputs clock (qubit p) (BlindStep.date l t) (-t) frame = data l p t ∧
    ShellSign.inputs clock (qubit p) (-BlindStep.date l t) t frame = data l p (-t) := by
  constructor
  · funext i
    ext x y
    exact viewed h (mid (l i) t) x y
  funext i
  ext x y
  rw [data,localEntry,negative]
  exact viewed h _ x y

theorem odd (m : R ∈ mixes (group I) (mat M)) (q : Fixed (group I) R)
    (l : I → Fin 3) (h : p ∈ Set.Icc (0:ℝ) 1) (g : Wins (BlindStep.date l t) M p) :
    0 < signal R l p t := by
  have u := center m q g allowed (-t) t
  have v := mirror m q g h allowed (-t) t
  have b : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [(view l h t).1,(view l h t).2] at u
  rw [(view l b t).1,(view l b t).2] at v
  unfold signal antisym
  linarith

theorem physical (M : Operator (I → Lab)) (l : I → Fin 3) :
    ∃ R : Mat (I → Lab), (∀ x y, R x y ≠ 0 → count x = count y) ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t, Wins (BlindStep.date l t) M p → 0 < signal R l p t := by
  obtain ⟨R,r,q⟩ := UnitaryAverage.exists_fixed (actions I) (mat M)
  exact ⟨R,fun _ _ h => balanced q h,fun _ h _ g => odd r q l h g⟩

end ClockNetwork.BlindFrame
