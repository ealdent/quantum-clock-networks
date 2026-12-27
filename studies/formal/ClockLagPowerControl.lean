import Formal.ClockLagPowerRate

/-!
A calibrated reader may use the reported step to attenuate a branch. Its allowed overall scale must nevertheless be bounded away from zero uniformly in that step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}

def Ready (d : I → Fin 3) (f : ℝ → ℝ → ℝ) :=
  ∃ b > (0:ℝ), ∀ t, Short t → ∀ u : ℝ, |u| ≤ b → ∃ M, Fits M ∧
    PortRead.Response (BlindStep.date d t) M (fun p => u*f t p)

theorem prepare (s : BlindStep.Signal d f) : Ready d f := by
  obtain ⟨b,j,w⟩ := s
  refine ⟨b,j,fun t x u e => ?_⟩
  obtain ⟨M,m,r⟩ := w u e
  exact ⟨M,m,r t x.openStep⟩

theorem Ready.agree (h : Ready d f) (v : ∀ t p, f t p = g t p) : Ready d g :=
  (show f = g from funext fun t => funext (v t)) ▸ h

theorem Ready.add (h : Ready d f) (v : Ready d g) :
    Ready d (fun t p => f t p + g t p) := by
  obtain ⟨b,q,r⟩ := h
  obtain ⟨c,j,s⟩ := v
  refine ⟨min b c/2,by positivity,fun t a u e => ?_⟩
  have y : |2*u| ≤ min b c := by rw [abs_mul,abs_of_pos two_pos];linarith
  obtain ⟨M,m,o⟩ := r t a _ (le_min_iff.mp y).1
  obtain ⟨N,n,l⟩ := s t a _ (le_min_iff.mp y).2
  refine ⟨_,BlindStep.mix_fits m n,fun p z k W w => ?_⟩
  obtain ⟨r₁,r₂⟩ := o p z k W w
  obtain ⟨s₁,s₂⟩ := l p z k W w
  rw [BlindStep.mixed,BlindStep.mixed,r₁,r₂,s₁,s₂]
  constructor <;> ring

theorem Ready.attenuate (h : Ready d f) (k : ℕ) :
    Ready d (fun t p => PortRead.gain t^k * f t p) := by
  obtain ⟨b,q,r⟩ := h
  refine ⟨b,q,fun t a u e => ?_⟩
  obtain ⟨y,z⟩ := (cosine a).1
  have g : |u*PortRead.gain t^k| ≤ b := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg y _)]
    exact (mul_le_of_le_one_right (abs_nonneg u) (pow_le_one₀ y z)).trans e
  simpa only [mul_assoc] using r _ a _ g

local instance (priority := 2000) : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2000) : DecidableEq (Fin 2 ⊕ I) :=
  fun x y => Classical.propDecidable (x=y)

theorem Ready.use (h : Ready d f) :
    Ready (BlindStep.put 0 1 d) (fun t p => PortRead.gain t * overlap p * f t p) := by
  obtain ⟨x,b,r⟩ := h
  refine ⟨x,b,fun t z u q => ?_⟩
  obtain ⟨M,m,o⟩ := r t z u q
  obtain ⟨N,n,l⟩ := r t z 0 (by rw [abs_zero];exact b.le)
  obtain ⟨T,e,v⟩ := BatchRead.assemble PortRead.allowed m n
  refine ⟨T,e,fun p g a W w => ?_⟩
  obtain ⟨p₁,p₂⟩ := BlindStep.yes 0 1 g w t a
  obtain ⟨r₁,r₂⟩ := o p g a W w
  obtain ⟨s₁,s₂⟩ := l p g a W w
  have j := BlindStep.split 0 1 d p a t W
  rw [j.1,j.2,v _ _ (PortRead.prepared g w _ _),v _ _ (PortRead.prepared g w _ _),
    p₁,p₂,(BlindStep.number t p).1,r₁,r₂,s₁,s₂]
  constructor <;> ring

end ClockNetwork.LagPower
