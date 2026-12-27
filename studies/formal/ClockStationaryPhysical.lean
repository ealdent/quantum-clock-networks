import Formal.ClockStationaryMinimum

/-!
For the actual clock, 28 marker values are necessary and sufficient
under the faithful encoding requirements. The marker can be used
to preserve the lamp probability in a stationary mixture.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Witness
include s h k
theorem twenty_eight (hd : 2 ≤ d) (j : a ≠ 0) :
    IsLeast (sizes (free G d) (prepTerm φ ψ Q) a) 28 := by
  have e := Offset.conserves Q s d
  have q (i : Fin 28) : Spectrum.Level (prepTerm φ ψ Q) (Spectrum.levels i) := by
    change Spectrum.levels i ∈ {t | Spectrum.Level (prepTerm φ ψ Q) t}
    rw [prepTerm,Spectrum.spectrum _ _ φ ψ h k hd]
    exact Set.mem_range_self _
  simpa only [Fintype.card_fin] using
    minimum (lift_sym _ e.herm) (Offset.symmetric _ _ _ _)
      (Offset.commutes _ _ _ e φ ψ).symm (bands φ ψ Q h k) q j

theorem steady_light :
    ∃ (I : Type) (_ : Fintype I) (E : I → ℝ)
        (code : (Space d (Bank d X) → ℂ) → I → (Space d (Bank d X) × Fin 28 → ℂ))
        (T : Operator (Space d (Bank d X) × Fin 28)),
      Effect T ∧ Commute (taggedLaw φ ψ Q a) T ∧
      (∀ u i, Eigen (taggedLaw φ ψ Q a) (E i) (code u i)) ∧
      (∀ u, ∑ i, weight (code u i) = weight u) ∧
      ∀ u, ∑ i, mean T (code u i) = mean (Storage.lamp d (Bank d X)) u := by
  let B := bands φ ψ Q h k
  have e := Offset.conserves Q s d
  have g : SymmetricOp (free G d) := lift_sym _ e.herm
  have t : Commute (free G d) (prepTerm φ ψ Q) := (Offset.commutes _ _ _ e φ ψ).symm
  let S := Reservoir.energyBasis g
  let D : Bands (free G d) (fun i : Set.range S.energy => i.val) :=
    fromLevels g Subtype.val_injective (Storage.cover S)
  obtain ⟨T,p,q,w⟩ := (recover B D a g (Offset.symmetric _ _ _ _) t
    (Storage.yes_effect (Storage.sharp (d:=d) (X:=Bank d X)))).mpr
    (Flag.free _ (Register.independentOp (copies G (Slots d)))).symm
  exact ⟨_,_,_,prepare B D,T,p,q,settled B D a g t,normalized B D,w⟩

end ClockNetwork.Stationary
