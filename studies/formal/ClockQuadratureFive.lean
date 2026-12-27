import Formal.ClockQuadratureCompass

/-!
Read both real components at zero and after a quarter turn.
A fifth question on the first component, half a cycle away,
removes the unknown probability baseline.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

def settings (g : ℝ) : Fin 5 → Bool × ℝ :=
  ![(false,0),(true,0),(false,π/g),(false,(π/2)/g),(true,(π/2)/g)]

def sample (g b : ℝ) (z : ℂ) (t : ℝ) (f : Bool) :=
  ClockTrials.read (settings g) (oriented (circle g b z) (t,f))

def record (b x y : ℝ) (f : Bool) : Fin 5 → ℝ :=
  ![b+x,b+y,b-x,b-ToneRead.signed f y,b+ToneRead.signed f x]

theorem values (d : g ≠ 0) (b t : ℝ) (z : ℂ) (f : Bool) :
    sample g b z t f = record b (rotating g z t).re (rotating g z t).im f := by
  have e : ∀ k, sample g b z t f k = circle g b z (settings g k).1
      (t+ToneRead.signed f (settings g k).2) := fun _ => rfl
  have a : ToneRead.signed f 0 = 0 := by cases f <;> simp [ToneRead.signed]
  funext k
  rw [e]
  fin_cases k
  · simpa [settings,record,a] using (axes g b t z).1
  · simpa [settings,record,a] using (axes g b t z).2
  · simp [settings,record,(axes ..).1,half d,sub_eq_add_neg]
  · simp [settings,record,(axes ..).1,quarter d]
    cases f <;> simp [ToneRead.signed,sub_eq_add_neg]
  simp [settings,record,(axes ..).2,quarter d]
  cases f <;> simp [ToneRead.signed]

end ClockNetwork.Quadrature
