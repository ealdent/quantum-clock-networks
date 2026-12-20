import Formal.ClockQuadratureSilent

/-!
The resource for reading direction is exactly sensitivity
to a relative time shift. On every sharp energy shell
without a doubly degenerate block, this is precisely
entanglement. The spectral condition is necessary.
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
variable {E : ℝ} {K : Type} [Fintype K]

def Changes (A : X → ℝ) (ρ : Mat (X × Y)) :=
  ∃ t, EnergyShell.rotate (delay A t) ρ ≠ ρ

omit [Fintype X] [Fintype Y] in
theorem changes : Changes A ρ ↔ Active A ρ := by
  constructor
  · rintro ⟨t,d⟩
    by_contra b
    exact d (passive b t)
  rintro ⟨i,j,y,g⟩
  have h := sub_ne_zero.mpr g
  have p : ToneRead.spin π = -1 := by
    apply Complex.ext <;> simp [(ToneRead.components _).1,(ToneRead.components _).2]
  refine ⟨π / gap A i j,fun k => ?_⟩
  have l := congrArg (fun u : Mat (X × Y) => u i j) k
  change EnergyShell.rotate _ ρ i j = _ at l
  rw [motion,rotating,mul_div_cancel₀ _ (show gap A i j ≠ 0 from h),p,neg_one_mul] at l
  apply y
  linear_combination -l / 2

theorem direction (k : Commute (totalLaw A B) ρ) (h : State ρ) :
    (Calibrated A B ρ ↔ Changes A ρ) ∧ (Detectable A ρ ↔ Changes A ρ) := by
  rw [changes]
  exact classification k h

theorem complete (A : X → ℝ) (B : Y → ℝ) (E : ℝ) :
    Thin A B E ↔ ∀ σ, State σ → Confined A B E σ →
      (Calibrated A B σ ↔ ¬ EnergyShell.Separable σ) := by
  constructor
  · exact fun c σ h k => (equivalence c k h).2.1
  intro p
  by_contra b
  obtain ⟨σ,h,k,e,g⟩ := silent b
  exact g ((classification (EnergyShell.stationary k) h).1.mp ((p σ h k).mpr e))

end ClockNetwork.Quadrature
