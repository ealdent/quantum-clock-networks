import Formal.ClockBinaryPurityModes

/-!
A mode constructed from a pointer of definite free energy
retains that free energy. Hence its visibility survives the
addition of the free generator without any further projection.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection Spectrum
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)

variable {F : Operator (Device d X)} {E : ℝ} (h : Conserving A B F E)
variable {w : Device d X → ℂ} (v : Eigen F E w)
include h

theorem track_commutes (p : Choice d) (l : Flags) : Commute (Spectrum.track A B p l) F := by
  unfold Spectrum.track
  split
  · rcases l with ⟨_|_,_|_,_|_⟩
    · exact Commute.one_left F
    · exact Commute.zero_left F
    · exact h.two p.2
    · exact Commute.zero_left F
    · exact h.one p.1
    · exact Commute.zero_left F
    · exact (h.two p.2).mul_left (h.one p.1)
    exact h.save.mul_left ((h.two p.2).mul_left (h.one p.1))
  exact Commute.one_left F

include v

theorem definite (f : Flags → ℂ) :
    Eigen (liftDevice F) E (Spectrum.mode A B φ ψ w f) := by
  funext ⟨p,l,k⟩
  change row (liftDevice F _) p l k =
    ((E:ℂ) • row (Spectrum.mode A B φ ψ w f) p l) k
  rw [Offset.slice,row_mode,map_smul,← commute_apply _ _ (track_commutes A B h p l),v,map_smul,
    smul_comm]

theorem joint (u : weight φ = 1) (t : weight ψ = 1) {r : ℝ}
    (g : Spectrum.Rate (initialState A B) w r) (a x : ℝ) (f : Flags → ℂ)
    (z : Solves 0 0 r x f) :
    Eigen (Offset.joint A B φ ψ F a) (E+a*x) (Spectrum.mode A B φ ψ w f) := by
  have q : Spectrum.Rate φ φ 0 := by simp [Spectrum.Rate,dot_self,u]
  have b : Spectrum.Rate ψ ψ 0 := by simp [Spectrum.Rate,dot_self,t]
  rw [Eigen,Offset.joint,LinearMap.add_apply,LinearMap.smul_apply,definite A B φ ψ h v,
    Spectrum.lift f A B φ ψ u t q b g x z,smul_smul,← add_smul,Complex.ofReal_add,
    Complex.ofReal_mul]

end ClockNetwork.BinaryPurity
