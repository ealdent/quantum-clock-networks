import Formal.ClockStationaryPreparation

/-!
One marker with 28 values suffices for every clock size. It is
correlated with the clock during preparation. The same map serves
all effects commuting with the free bank law.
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
abbrev free (G : Operator X) (d : ℕ) [NeZero d] := liftDevice (deviceEnergy G d)
abbrev prepTerm := Offset.law (Register.left Q d) (Register.right Q d) φ ψ
abbrev taggedLaw := joint (free G d) (prepTerm φ ψ Q) Spectrum.levels a
def bands : Bands (prepTerm φ ψ Q) Spectrum.levels :=
  fromLevels (Offset.symmetric _ _ _ _) Spectrum.ordered.injective
    (Spectrum.label _ _ φ ψ h k)

def attach := mark (bands φ ψ Q h k)

include s
theorem exact_joint (M : Operator (Space d (Bank d X))) (m : Effect M) :
    (∃ T, Effect T ∧ Commute (taggedLaw φ ψ Q a) T ∧
      ∀ u, mean T (attach φ ψ Q h k u) = mean M u) ↔ Commute (free G d) M := by
  have e := Offset.conserves Q s d
  exact test_iff (bands φ ψ Q h k) a (lift_sym _ e.herm)
    (Offset.symmetric _ _ _ _) (Offset.commutes _ _ _ e φ ψ).symm m

theorem light :
    ∃ T, Effect T ∧ Commute (taggedLaw φ ψ Q a) T ∧
      ∀ u, mean T (attach φ ψ Q h k u) = mean (Storage.lamp d (Bank d X)) u :=
  (exact_joint φ ψ Q a s h k _ (Storage.yes_effect Storage.sharp)).mpr
    (Flag.free _ (Register.independentOp (copies G (Slots d)))).symm

theorem tag_energy {u : Space d (Bank d X) → ℂ} {e : ℝ} (q : Eigen (free G d) e u) :
    Eigen (taggedLaw φ ψ Q a) e (attach φ ψ Q h k u) :=
  stationary (bands φ ψ Q h k) a (lift_sym _ (Offset.conserves Q s d).herm)
    (Offset.commutes _ _ _ (Offset.conserves Q s d) φ ψ).symm q

end ClockNetwork.Stationary
