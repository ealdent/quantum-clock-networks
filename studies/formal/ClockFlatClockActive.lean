import Formal.ClockFlatClockMargins

/-!
The clocks are entangled and respond to the relative
shift. Two inputs already allow a reliable statistical
decision, even when more are needed to certify a sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
variable {A B : Z → ℝ} {E : ℝ} {x y : Z × Z}


theorem off_diagonal (e : i ≠ j) :
    clock Z (i,i) (j,j) = -(((Fintype.card Z : ℂ) - 1)⁻¹ * (Fintype.card Z : ℂ)⁻¹) := by
  rw [clock,value,inside (member i) (member j),labels,if_neg (by simp [e]),
    zero_sub,mul_neg]

theorem active (e : A i ≠ A j) : Quadrature.Active A (clock Z) := by
  have t : i ≠ j := fun h => e (congrArg A h)
  have b : 2 ≤ (matched Z).card :=
    one_lt_card.mpr ⟨(i,i),member i,(j,j),member j,fun h => t (congrArg Prod.fst h)⟩
  have q := den b
  rw [labels] at b q
  have p : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card Z ≠ 0 by omega)
  refine ⟨(i,i),(j,j),?_,e⟩
  rw [off_diagonal t]
  exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero q) (inv_ne_zero p))

theorem joint (p : ∀ i, A i + B i = E) (e : A i ≠ A j) :
    Quadrature.Changes A (clock Z) ∧ ¬EnergyShell.Separable (clock Z) ∧
    Quadrature.Calibrated A B (clock Z) := by
  have g := Quadrature.classification (conserved p) (law p e).1
  have a := active e
  exact ⟨Quadrature.changes.mpr a,fun k => Quadrature.rigid (confined p) k (g.2.mpr a),
    g.1.mpr a⟩

theorem pair_advantage (p : ∀ i, A i + B i = E) (e : A i ≠ A j)
    (b : ExchangeRead.Short (ExchangeRead.localFreq (Y:=Z) A) s) (t : ℝ) (f : Bool) :
    1/2 < ExchangeRead.win
      (ExchangeRead.reader (EnergyShell.energy A B) (ExchangeRead.localFreq A) s)
      (ExchangeRead.localFreq A) (clock Z) t s f :=
  (ExchangeRead.direction (conserved p) (law p e).1 b t f).mpr (joint p e).1

end ClockNetwork.FlatClock
