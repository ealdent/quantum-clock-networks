import Formal.ClockPhaseAccuracyCauchy

/-!
For an arbitrary finite ensemble and any binary effect,
the classical outcome affinity dominates the real overlap
of the corresponding ensemble vectors. We can absorb an
arbitrary overall phase into the second set of vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


theorem residual (T : Operator Z) (u : I → Z → ℂ) (h : ∑ k, weight (u k) = 1) :
    ∑ k, mean (1-T) (u k) = 1 - ∑ k, mean T (u k) := by
  simp only [mean,LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_self,
    Complex.sub_re,Complex.ofReal_re,sum_sub_distrib,h]

theorem fidelity (h : Effect T) (u v : I → Z → ℂ)
    (a : ∑ k, weight (u k) = 1) (b : ∑ k, weight (v k) = 1) :
    ∑ k, (dot (u k) (v k)).re ≤
      DualTone.affinity (∑ k, mean T (u k)) (∑ k, mean T (v k)) := by
  have y := sum_cross (Abstain.complement h) u v
  rw [residual T u a,residual T v b] at y
  simp only [LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,Complex.sub_re,
    sum_sub_distrib] at y
  rw [DualTone.affinity]
  linarith only [sum_cross h u v,y]

theorem mass {u : I → Z → ℂ} (a : State (∑ k, ray (u k))) : ∑ k, weight (u k) = 1 := by
  have e := a.normalized
  simp only [Matrix.trace_sum,trace_ray,← Complex.ofReal_sum] at e
  exact_mod_cast e

theorem ensemble (h : Effect T) (u v : I → Z → ℂ) (a : State ρ) (b : State σ)
    (p : ρ = ∑ k, ray (u k)) (q : σ = ∑ k, ray (v k)) :
    ∑ k, (dot (u k) (v k)).re ≤
      DualTone.affinity (probability T ρ) (probability T σ) := by
  subst ρ σ
  simp only [MixedReference.sum_prob,prob_ray]
  exact fidelity h u v (mass a) (mass b)

end ClockNetwork.PhaseAccuracy
