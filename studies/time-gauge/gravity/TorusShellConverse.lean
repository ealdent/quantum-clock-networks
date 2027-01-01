import TorusShellCalibrate

/-! # A necessary and sufficient condition for a single family of projected preparations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def FadesAt (α : Labels) : Prop :=
  Fading (fun _ => rawQ b ρ 1 α) (fun _ => rawP b ρ 1 α)

def TracksAt (α : Labels) (ψ : ℝ → ↥neutral) (J : ℝ → Finset Site) : Prop :=
  Tracks (fun _ => b) (fun _ => ρ) ψ J (fun _ => rawQ b ρ 1 α) (fun _ => rawP b ρ 1 α)

variable {b ρ} {α : Labels} {t : ℝ → Packet.Tile} {ε : ℝ → ℝ}

theorem Calibrated.tracks (hc : Calibrated b ρ α t ε) (hf : FadesAt b ρ α)
    {J : ℝ → Finset Site} (hj : Criterion (fun _ => b) J) :
    TracksAt b ρ α (fun h => (t h).packet h) J := by
  intro R hR
  let W := fun h => (sample ((t h).packet h) h).real
      (orbitTest b ρ (J h) R (rawQ b ρ 1 α) (rawP b ρ 1 α))ᶜ
  have hw : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have htl := hc.small.add ((hj (((R/2)/2)^2) (by positivity)).const_mul 2)
    rw [mul_zero,add_zero] at htl
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ htl
    obtain ⟨D,hD⟩ := hf.tail _ (half_pos hR)
    filter_upwards [self_mem_nhdsWithin,hc.active.eventually (eventually_ge_atTop D),
      hc.controlled hR] with h hh hS hC
    exact transfer b ρ (t h) hh hR.le (J h)
      (fun i hi => hD h hh i (fun hmem => hi (hS hmem))) hC

  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hw
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  unfold W
  rw [sample_compl ((t h).unit hh) _ (orbit_meas _ _ _ _ _ _),sub_sub_cancel]

/-- The preparation and the selected finite supports are independent of the
user's growing test sets J. The iff is simultaneous over all such sets. -/
theorem calibrated_iff (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ha : Packet.Balanced α) (hf : FadesAt b ρ α) :
    ∃ ψ : ℝ → ↥neutral, Packet.Initialized α ψ ∧
      ∀ J : ℝ → Finset Site, TracksAt b ρ α ψ J ↔ Criterion (fun _ => b) J := by
  obtain ⟨t,ε,hc⟩ := calibrate b ρ ha
  refine ⟨_,hc.initialized,fun J => ⟨?_,hc.tracks hf⟩⟩
  intro h
  exact Tracks.necessary h (fun _ hh => hc.initialized.unit hh) hf

theorem possible_iff (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ha : Packet.Balanced α) (hf : FadesAt b ρ α) (J : ℝ → Finset Site) :
    (∃ ψ : ℝ → ↥neutral, (∀ h > 0, ‖ψ h‖ = 1) ∧ TracksAt b ρ α ψ J) ↔
      Criterion (fun _ => b) J := by
  constructor
  · rintro ⟨ψ,hψ,h⟩
    exact Tracks.necessary h hψ hf
  intro hj
  obtain ⟨ψ,hψ,he⟩ := calibrated_iff b ρ ha hf
  exact ⟨ψ,fun _ hh => hψ.unit hh,(he J).mpr hj⟩

#print axioms calibrated_iff
#print axioms possible_iff

end ADM.Quantum.AntiWick.Infinite.Shell
