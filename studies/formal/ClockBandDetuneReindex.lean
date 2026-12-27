import Formal.ClockBandDetuneSingle

/-!
Transport effects and Born probabilities along a
bijection of finite bases. This will identify the
two-port tensor product with a Boolean-indexed batch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift
open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def transport (e : I ≃ Z) (T : Operator Z) := op ((mat T).submatrix e e)

theorem act (e : I ≃ Z) (T : Operator Z) (u : I → ℂ) (i : I) :
    transport e T u i = T (u ∘ e.symm) (e i) := by
  have k := e.sum_comp (fun j => mat T (e i) j * (u ∘ e.symm) j)
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at k
  exact k.trans (congrArg (fun D : Operator Z => D (u ∘ e.symm) (e i)) (BinarySign.recover T))

theorem normal (e : I ≃ Z) (T : Operator Z) (u : I → ℂ) :
    transport e T u ∘ e.symm = T (u ∘ e.symm) := by
  funext i
  rw [Function.comp_apply,act,Equiv.apply_symm_apply]

theorem inner (e : I ≃ Z) (u v : I → ℂ) :
    dot (u ∘ e.symm) (v ∘ e.symm) = dot u v :=
  e.symm.sum_comp (fun i => conj (u i) * v i)

theorem mean_eq (e : I ≃ Z) (T : Operator Z) (u : I → ℂ) :
    mean (transport e T) u = mean T (u ∘ e.symm) := by
  rw [mean,mean,← inner e,normal]

theorem valid (e : I ≃ Z) (g : Effect T) : Effect (transport e T) := by
  refine ⟨?_,fun u => by rw [mean_eq];exact g.lower _,fun u => ?_⟩
  · intro u v
    rw [← inner e,← inner e (transport e T u),normal,normal,g.herm]
  rw [mean_eq]
  exact (g.upper _).trans_eq (e.symm.sum_comp (fun i => Complex.normSq (u i)))

theorem probability_eq (e : I ≃ Z) (T : Operator Z) (ρ : Mat Z) :
    probability (transport e T) (ρ.submatrix e e) = probability T ρ := by
  simp only [Epoch.total,transport,BinarySign.matrix,Matrix.submatrix_apply]
  conv_rhs => rw [← e.sum_comp]
  apply sum_congr rfl
  intro i _
  exact e.sum_comp (fun j => (mat T (e i) j * ρ j (e i)).re)

end ClockNetwork.BandDetune
