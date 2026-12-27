import Formal.ClockAbstainRetry

/-!
For a positive finite density matrix an event has zero
probability exactly when its effect annihilates every
column of the matrix. This avoids choosing a particular
purification in the protocol.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def Kills (T : Operator Z) (ρ : Mat Z) := ∀ j, T (fun i => ρ i j) = 0

theorem zero_of_weight (b : weight v = 0) : v = 0 := by
  funext i
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).mp b i (mem_univ _))

theorem kills (h : ρ.PosSemidef) (g : Effect T) :
    probability T ρ = 0 ↔ Kills T ρ := by
  constructor
  · intro b
    obtain ⟨u,rfl⟩ := ProgramPacking.rays h
    rw [MixedReference.sum_prob] at b
    simp only [prob_ray] at b
    have a (j : Z) : T (u j) = 0 := by
      apply zero_of_weight
      apply le_antisymm _ (weight_nn _)
      exact (yes g (u j)).trans_eq ((sum_eq_zero_iff_of_nonneg
        (fun i _ => g.lower (u i))).mp b j (mem_univ j))
    intro j
    have r : (fun i => (∑ k, ray (u k)) i j) = ∑ k, conj (u k j) • u k := by
      funext i
      simp only [Matrix.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ray,
        Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]
      exact sum_congr rfl fun _ _ => mul_comm ..
    rw [r,map_sum]
    exact sum_eq_zero fun k _ => by rw [map_smul,a,smul_zero]
  intro b
  have k : mat T * ρ = 0 := by
    ext i j
    have e := congrFun (b j) i
    rw [← recover T,BinarySign.apply] at e
    exact e
  change (mat T * ρ).trace.re = 0
  rw [k,Matrix.trace_zero,Complex.zero_re]

theorem reports (h : ρ.PosSemidef) (g : Effect T) :
    0 < probability T ρ ↔ ¬ Kills T ρ := by
  rw [← kills h g]
  exact ⟨fun p => p.ne',fun p => lt_of_le_of_ne (Frozen.interval h g).1 (Ne.symm p)⟩

end ClockNetwork.Batch
