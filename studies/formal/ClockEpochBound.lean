import Formal.ClockEpochPinch

/-!
Maximize the minimum of a linear Born score over one
unknown origin. Zero the nonresonant entries first, then
use the positive spectral subspace. Every competing effect
has an unfavorable real origin after any given cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {T : Operator Z}

theorem unfavourable (F : Z → ℝ) (τ : Mat Z) (T : Operator Z) (c : ℝ) :
    ∃ t ≥ c, BinaryStates.probability T (shifted F τ t) ≤
      BinaryStates.probability T (pinch F τ) := by
  let b := c + ∑ k, |dates F k|
  have e := finite_average F (shifted F τ b) T
  rw [erase] at e
  obtain ⟨k,h⟩ := some_le (g:=fun k =>
    BinaryStates.probability T (shifted F (shifted F τ b) (dates F k))) e.le
  rw [compose] at h
  refine ⟨b + dates F k,?_,h⟩
  have p : |dates F k| ≤ ∑ i, |dates F i| :=
    single_le_sum (f:=fun i => |dates F i|) (fun _ _ => abs_nonneg _) (mem_univ k)
  unfold b
  linarith [neg_le_abs (dates F k)]

def peak (F : Z → ℝ) (h : ρ.IsHermitian) := positive (herm F h)
def best (F : Z → ℝ) (h : ρ.IsHermitian) := choice (herm F h)

theorem optimal (F : Z → ℝ) (h : ρ.IsHermitian) (c : ℝ) :
    let T := best F h
    Effect T ∧ Commute (law F) (mat T) ∧
    (∀ t, BinaryStates.probability T (shifted F ρ t) = peak F h) ∧
    ∀ U : Operator Z, Effect U → ∃ t ≥ c, BinaryStates.probability U (shifted F ρ t) ≤ peak F h := by
  have r := commutes_matrix (herm F h) (diagonal_law (fixed F ρ))
  obtain ⟨a,p,m⟩ := BinarySign.optimal (herm F h)
  refine ⟨a,r,fun t => (held r ρ t).trans p,fun U u => ?_⟩
  obtain ⟨t,v,w⟩ := unfavourable F ρ U c
  exact ⟨t,v,w.trans (m U u)⟩

omit [Fintype Z] in
theorem linear (F : Z → ℝ) (ρ σ : Mat Z) (t : ℝ) :
    shifted F (ρ - σ) t = shifted F ρ t - shifted F σ t := by
  ext i j
  rw [entry,Matrix.sub_apply,Matrix.sub_apply,entry,entry,mul_sub]

theorem difference (T : Operator Z) (ρ σ : Mat Z) :
    BinaryStates.probability T (ρ - σ) =
      BinaryStates.probability T ρ - BinaryStates.probability T σ := by
  rw [BinaryStates.probability,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re];rfl

theorem conserved (F : Z → ℝ) (h : ρ.IsHermitian) (a : ExchangeRead.Stationary H ρ) :
    Commute (law H) (mat (best F h)) := by
  apply commutes_matrix
  apply diagonal_law
  intro i j g
  by_cases p : F i = F j
  · rw [pinch,if_pos p] at g;exact a i j g
  exact (g (by rw [pinch,if_neg p])).elim

end ClockNetwork.Epoch
