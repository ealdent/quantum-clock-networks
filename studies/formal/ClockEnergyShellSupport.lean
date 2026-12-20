import Formal.ClockEnergyShellLeakage

/-!
For a positive matrix, a zero diagonal probability forces
the entire corresponding row and column to vanish. Thus
zero leakage implies support on a single energy even when
stationarity was not assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate ComplexOrder
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}

def Confined (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (ρ : Mat (X × Y)) :=
  ∀ i j, ρ i j ≠ 0 → energy A B i = E ∧ energy A B j = E

omit [Fintype Z] in
theorem pieces (v : I → Z → ℂ) (z : Z) :
    ((∑ i, ray (v i)) z z).re = ∑ i, Complex.normSq (v i z) := by
  rw [Matrix.sum_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (v i z * conj (v i z)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem populated {σ : Mat Z} (h : σ.PosSemidef) {i j : Z} (e : σ i j ≠ 0) :
    0 < (σ i i).re ∧ 0 < (σ j j).re := by
  obtain ⟨v,rfl⟩ := ProgramPacking.rays h
  rw [Matrix.sum_apply] at e
  obtain ⟨k,_,a⟩ := exists_ne_zero_of_sum_ne_zero e
  change v k i * conj (v k j) ≠ 0 at a
  have b : v k i ≠ 0 := left_ne_zero_of_mul a
  have c : v k j ≠ 0 := by simpa using right_ne_zero_of_mul a
  rw [pieces,pieces]
  exact ⟨sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨k,mem_univ _,Complex.normSq_pos.mpr b⟩,sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨k,mem_univ _,Complex.normSq_pos.mpr c⟩⟩

theorem positive {σ : Mat Z} (h : σ.PosSemidef) (i : Z) : 0 ≤ (σ i i).re := by
  obtain ⟨v,rfl⟩ := ProgramPacking.rays h
  rw [pieces]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem confined (h : State ρ) (e : leakage A B E ρ = 0) : Confined A B E ρ := by
  rw [amount] at e
  have b : ∀ i, 0 < (ρ i i).re → energy A B i = E := by
    intro i p
    have l := (sum_eq_zero_iff_of_nonneg
      (fun j _ => ite_nonneg le_rfl (positive h.positive j))).mp e i (mem_univ _)
    by_contra g
    rw [if_neg g] at l
    exact p.ne' l
  intro i j a
  have w := populated h.positive a
  exact ⟨b i w.1,b j w.2⟩

end ClockNetwork.EnergyShell
