import Formal.ClockEnergyShellRead

/-!
For separated products chosen by a hidden independent
lottery, the phase response inside a sector and outside
it are each controlled by the same leakage probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}

omit [Fintype X] [Fintype Y] [Fintype K] in
theorem masked (D : X × Y → Prop) (L : X → K) (φ : K → ℂ) (v : X × Y → ℂ) :
    part D (localPhase L φ) * v = part D (change L φ v) := by
  funext z
  by_cases e : D z <;> simp [part,e,localPhase,change]

omit [Fintype K] in
theorem convex (D S : X × Y → Prop) (L : X → K) (M : Operator (X × Y))
    (h : Separable ρ) (φ ψ : K → ℂ)
    (b : ∀ a b, |mean M (part S (change L φ (Apparatus.product a b))) -
      mean M (part S (change L ψ (Apparatus.product a b)))| ≤
        spill D (Apparatus.product a b)) :
    |answer M ρ (part S (localPhase L φ)) - answer M ρ (part S (localPhase L ψ))| ≤
      outsideMass D ρ := by
  obtain ⟨J,_,w,a,c,p,_,_,_,rfl⟩ := h
  rw [integrate,integrate,← sum_sub_distrib,spill_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [masked,masked,← mul_sub,abs_mul,abs_of_nonneg (p i)]
  exact mul_le_mul_of_nonneg_left (b _ _) (p i)

theorem inside (L : X → K) (R : Y → K) (h : Separable ρ) (g : Effect M)
    (p : UnitPhases φ) (q : UnitPhases ψ) :
    |answer M ρ (part (aligned L R) (localPhase L φ)) -
      answer M ρ (part (aligned L R) (localPhase L ψ))| ≤ outsideMass (aligned L R) ρ :=
  convex _ _ L M h φ ψ fun a b => pure L R a b g p q

omit [Fintype K] in
theorem rest (D : X × Y → Prop) (L : X → K) (h : Separable ρ) (g : Effect M)
    (p : UnitPhases φ) (q : UnitPhases ψ) :
    |answer M ρ (part (fun z => ¬D z) (localPhase L φ)) -
      answer M ρ (part (fun z => ¬D z) (localPhase L ψ))| ≤ outsideMass D ρ :=
  convex _ _ L M h φ ψ fun a b => outside D L (Apparatus.product a b) g p q

end ClockNetwork.EnergyShell
