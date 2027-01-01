import TorusRayEvolution
import TorusPacketObservables
import TorusChoice

/-! # Short log-scale intervals and local physical data at launch -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

abbrev Family := ℝ → Path ↥neutral

/-- Equicontinuity of the generators before the factor κ/ℏ. -/
def Stable (A : Family) (s : ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ h > 0, ∀ v : ℝ, |v-s| < δ → ‖(A h).H v - (A h).H s‖ ≤ ε

/-- Launch symbols in physical units, possibly varying with h. Their local
limit is tested before anti-Wick compression, only near the given center. -/
def Center (A : Family) (s : ℝ) (α : Labels) (L : ℝ) : Prop :=
  ∃ (f : ℝ → Labels → ℝ) (hf : ∀ h, Measurable (f h)) (C : ℝ)
      (hb : ∀ h y, |f h y| ≤ C) (hi : ∀ h, ∀ j : I, Invariant (AntiWick.Infinite.component j) (f h)),
    (∀ ε > 0, ∃ U ∈ 𝓝 α, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ U, |f h z - L| < ε) ∧
    ∀ h > 0, (A h).H s = AntiWick.Infinite.Packet.observable (f h) (hf h) (hb h) (hi h) h

variable {A : Family} {α : Labels} {L : ℝ} {ψ : ℝ → ↥neutral}

theorem central (hc : Center A s α L) (hψ : Localized α ψ) :
    Tendsto (fun h => ‖(A h).H s (ψ h) - (L : ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨f,hf,C,hb,hi,he,h⟩ := hc
  refine Tendsto.congr' ?_ (hψ.varying (fun t => scaled (f t) t)
    (fun t => AntiWick.Infinite.Packet.scaled_measurable (hf t) t)
    (fun t => AntiWick.Infinite.Packet.scaled_bound (hb t) t)
    (fun t => AntiWick.Infinite.Packet.scaled_invariant (hi t) t) L ?_)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [h v hv]
    rfl
  · intro ε hε
    obtain ⟨U,hU,hu⟩ := he ε hε
    exact ⟨U,hU,hu.mono fun _ hh y hy => hh _ hy⟩

theorem near (ha : Stable A s) (hc : Center A s α L) (hψ : Localized α ψ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v : ℝ, |v-s| < δ →
      ‖(A h).H v (ψ h) - (L : ℂ) • ψ h‖ ≤ ε := by
  obtain ⟨δ,hd,ht⟩ := ha (ε/2) (half_pos he)
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,(central hc hψ).eventually (gt_mem_nhds (half_pos he))]
    with h hh h0 v hv
  have hp := ((A h).H v - (A h).H s).le_opNorm (ψ h)
  rw [ContinuousLinearMap.sub_apply,hψ.unit h hh,mul_one] at hp
  rw [← dist_eq_norm]
  refine (dist_triangle _ ((A h).H s (ψ h)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  exact (add_le_add (hp.trans (ht h hh v hv)) h0.le).trans_eq (add_halves _)

#print axioms central
#print axioms near

end ADM.Quantum.TorusAtlas.Clip.Short
