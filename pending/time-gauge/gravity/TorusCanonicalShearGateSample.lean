import TorusCanonicalShearGateSpectator
import TorusCanonicalShearGateOrders
import TorusCanonicalEncode
import TorusCanonicalPhysical
import SliceBranchMeterBase

/-! # The evolved shear on a kicked radiative code -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}


/-- Heisenberg shear on the launch slice. The coupling contains no launch label. -/
def sampleAt (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h t : ℝ) : End :=
  observe (clockU (atPlanck β h) ρ w t) (Readout.meter a ρ j h)

theorem sampleAt_sa (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h t : ℝ) : IsSelfAdjoint (sampleAt w β ρ j h t) := by
  change star (sampleAt w β ρ j h t) = _
  rw [sampleAt,← observe_star,(Readout.hermitian a ρ j h).star_eq]

theorem sampleAt_norm (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h t : ℝ) : ‖sampleAt w β ρ j h t‖ ≤ 1 := by
  rw [sampleAt,observe_norm]
  exact Readout.contraction _ _ _ _

/-- The classical data enter through preparation only. The same neutral reserve
can be used for each kick. -/
def pre (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p h : ℝ) : Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (Causal.gate (pulse_unitary a ρ j h p)).toLinearIsometry.comp (J.physical R)

theorem pre_apply (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p h : ℝ) (x : Fock.Space) :
    pre J R a ρ j p h x = pulse a ρ j h p (J.physical R x) := rfl

theorem pre_localized (q : Launch u a j p T ε γ) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Reserve E)
    (R : ℕ) (μ : Multiset WaveMode) :
    AntiWick.Infinite.Packet.Localized (Motion.label β ρ γ 0)
      (fun h => pre J R a ρ j p h (waveBasis μ)) := by
  simp only [pre_apply,waveBasis_apply,physical_ket]
  apply Spectator.ket_localized q w.pos
  intro hj
  obtain ⟨k,_,b,h⟩ := occupation_inside J R μ (Finset.Subset.refl _) _ hj
  cases h

theorem sampleAt_basis (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      ‖sampleAt w β ρ j h t (pre J R a ρ j p h (waveBasis μ)) -
        (pointer u a γ j t:ℂ) • pre J R a ρ j p h (waveBasis μ)‖ < δ := by
  filter_upwards [Readout.strong q.segment w hb (pre_localized q w β ρ J R μ) j δ hδ]
    with h he t ht
  rw [sampleAt,observe_apply,← (clockU (atPlanck β h) ρ w t).norm_map (_ - _),map_sub,
    LinearIsometryEquiv.apply_symm_apply,map_smul]
  exact lt_of_abs_lt (he t ht)

#print axioms sampleAt_basis
#print axioms sampleAt_sa
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
