import Formal.ClockExchangeLimitMoments

/-!
The zero-chord mass includes every diagonal entry, and coincident phases on coherent off-diagonal entries add a strictly positive cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}


def collision (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  PhaseCircle.atom (mass ρ) (gap F s)

def Separated (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  ∀ i j, ρ i j ≠ 0 → sin (ExchangeRead.angle F s i j) = 0 → i = j

theorem expand (ρ : Mat Z) :
    diagonalMass ρ = ∑ p : Z × Z, if p.1 = p.2 then mass ρ p else 0 := by
  simp [diagonalMass,Fintype.sum_prod_type,mass]

omit [Fintype Z] in
theorem submass (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (p : Z × Z) :
    (if p.1 = p.2 then mass ρ p else 0) ≤
    if sin (gap F s p) = 0 then mass ρ p else 0 := by
  obtain ⟨i,j⟩ := p
  by_cases h : i = j
  · subst j;simp [gap,ExchangeRead.angle]
  exact le_trans (ite_eq_right_iff.mpr (fun e => (h e).elim)).le
    (ite_nonneg (sq_nonneg _) le_rfl)

theorem minimum (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    diagonalMass ρ ≤ collision F ρ s := by
  rw [expand]
  exact sum_le_sum fun i _ => submass F ρ s i

theorem no_extra (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    diagonalMass ρ = collision F ρ s ↔ Separated F ρ s := by
  rw [expand,collision,PhaseCircle.atom,
    sum_eq_sum_iff_of_le (fun i _ => submass F ρ s i)]
  constructor
  · intro e i j u v
    have g := e (i,j) (mem_univ _)
    by_contra h
    simp [gap,h,v,mass] at g
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr u) g.symm
  intro h p _
  obtain ⟨i,j⟩ := p
  by_cases u : ρ i j = 0
  · simp [mass,u]
  by_cases v : sin (ExchangeRead.angle F s i j) = 0
  · simp [gap,h i j u v,ExchangeRead.angle]
  have l : i ≠ j := by rintro rfl;simp [ExchangeRead.angle] at v
  simp [gap,v,l]

end ClockNetwork.ExchangeLimit
