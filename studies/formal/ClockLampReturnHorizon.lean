import Formal.ClockLampReturnGuess

/-!
Date identification with a bounded number of fresh queries.
Even the best plan designed after learning the whole candidate
list cannot beat chance uniformly over large spacings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Selection Reservoir
variable {ε τ : ℝ} {I : Type} [Fintype I]

theorem ambiguous (a : ℝ) (m N : ℕ) [NeZero m] (e : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∃ τ ∈ Set.Icc T (T+L), ∀ t : ℝ,
      ∀ D : Plan a (Fin m), D.depth ≤ N → accuracy D t τ ≤ 1/(m:ℝ)+ε := by
  let δ := ε / (((N:ℝ)+1)*m)
  have v : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have g : 0 < δ := by unfold δ; positivity
  obtain ⟨L,k,r⟩ := common a g
  refine ⟨L,k,fun T => ?_⟩
  obtain ⟨τ,j,q⟩ := r T
  refine ⟨τ,j,fun t D f => (estimate D t g q).trans (add_le_add le_rfl ?_)⟩
  have h : (D.depth:ℝ) ≤ (N:ℝ)+1 := by
    exact_mod_cast f.trans (Nat.le_succ N)
  apply (mul_le_mul_of_nonneg_right h (mul_pos v g).le).trans_eq
  rw [← mul_assoc,mul_div_cancel₀ _ (show ((N:ℝ)+1)*m ≠ 0 by positivity)]

def guarantees (a M : ℝ) (m N : ℕ) :=
  {x : ℝ | ∀ τ > M, ∀ t : ℝ, ∃ D : Plan a (Fin m), D.depth ≤ N ∧ x ≤ accuracy D t τ}

theorem chance (a M : ℝ) (m N : ℕ) [NeZero m] :
    IsGreatest (guarantees a M m N) (1/(m:ℝ)) := by
  obtain ⟨D,k,g⟩ := random a m
  refine ⟨fun τ _ t => ⟨D,k.le.trans (Nat.zero_le N),(g _ _).ge⟩,fun x h => ?_⟩
  by_contra! b
  have e : 0 < (x-1/(m:ℝ))/2 := by linarith
  obtain ⟨L,_,r⟩ := ambiguous a m N e
  obtain ⟨τ,j,q⟩ := r (M+1)
  obtain ⟨U,f,y⟩ := h τ (by linarith [j.1]) 0
  linarith only [q 0 U f,y,b]

end ClockNetwork.LampReturn
