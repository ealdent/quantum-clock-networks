import Formal.ClockOffsetPhysical
import Formal.ClockOffsetGap

/-!
A stationary displacement experiment on two clock banks.
This statement combines energy conservation, uniqueness,
the gap and the unconditional outcome law for actual rings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

set_option synthInstance.maxSize 512

variable {n r : ℕ} [NeZero n] [NeZero r] [Fact (2 < n)]
variable (e : (n:ZMod r) ≠ 0) (φ ψ : Source d)

theorem experiment (hd : 2 ≤ d) (h : weight φ = 1) (k : weight ψ = 1) :
    let A := left (standing e) d
    let B := right (standing e) d
    let u := prepare A B φ ψ
    let H := law A B φ ψ
    let F := liftDevice (deviceEnergy (ringOp n r) d)
    SymmetricOp H ∧ Commute H F ∧ weight u = 1 ∧
    Eigen F (Register.total d (spacing n)) u ∧
    (∀ v, Eigen H 0 v ↔ ∃ c : ℂ, v = c • u) ∧
    (∃ t : ℝ, cubic t = 0 ∧ 133801737490/10^12 ≤ t ∧ t ≤ 133801737491/10^12 ∧
      IsLeast (orthogonalEnergies A B φ ψ) t) ∧
    (∀ y m, observed u y m = Complex.normSq (φ (m+y))*Complex.normSq (ψ y)/5) ∧
    ∑ x, decoded u x = 1/5 := by
  let A := left (standing e) d
  let B := right (standing e) d
  obtain ⟨a,_,b,_,c⟩ := selection A B φ ψ h k
  obtain ⟨t,w,g,f,j,_⟩ := preparation_gap A B φ ψ h k hd
  exact ⟨a,commutes _ _ _ (conserves (standing e) ring_sym d) φ ψ,b,
    policy_energy (standing e) _,c,⟨t,w,g,f,j⟩,fun y m => reading A B φ ψ m y,
    done A B φ ψ h k⟩

end ClockNetwork.Offset
