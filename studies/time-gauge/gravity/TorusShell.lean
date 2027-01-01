import TorusShellChart

/-! # Sharp raw-block tracking on the torus

The double-logarithmic margin is necessary for arbitrary normalized physical
states. For bounded width and reciprocal width it is sufficient for one
family of neutral preparations, fixed independently of the section growth.
The reference is any balanced center with vanishing normalized wave tails.
-/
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


/-- Uniform in the choice of cutoff function, with one state family prepared
before taking the cutoff. The third statement quantifies over every other
physical preparation, including arbitrary entanglement. -/
theorem sharp {α : Labels} (hb : Packet.Balanced α) (hf : FadesAt b ρ α)
    {K : ℝ} (hK : ∀ i, gain b i ≤ K) :
    ∃ ψ : ℝ → ↥neutral, Packet.Initialized α ψ ∧
      ∀ n : ℝ → ℝ, Tendsto n (𝓝[>] 0) atTop →
        (TracksAt b ρ α ψ (fun h => cutoff (n h)) ↔
          Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop) ∧
        ((∃ φ : ℝ → ↥neutral, (∀ h > 0, ‖φ h‖ = 1) ∧
            TracksAt b ρ α φ (fun h => cutoff (n h))) ↔
          Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop) := by
  obtain ⟨ψ,hψ,he⟩ := calibrated_iff b ρ hb hf
  refine ⟨ψ,hψ,fun n hn => ?_⟩
  have ht := criterion_iff_margin (B:=fun _ => b) (K:=K) hn
    (Eventually.of_forall fun _ i _ => hK i)
  exact ⟨(he _).trans ht,(possible_iff b ρ hb hf _).trans ht⟩

/-- The same sharp threshold on a point of the gravitational vacuum chart,
using its genuine signed translation charge. -/
theorem vacuum_sharp {s c : ℝ} {d : TorusAtlas.State} (u : TorusAtlas.Atlas s c)
    (hd : TorusAtlas.Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (hx : Decay d.2.1) (hp : Decay d.2.2) {K : ℝ} (hK : ∀ i, gain b i ≤ K) :
    ∃ ψ : ℝ → ↥neutral,
      Packet.Initialized (Packet.Chart.canonical b ρ d.2.1 d.2.2) ψ ∧
      ∀ n : ℝ → ℝ, Tendsto n (𝓝[>] 0) atTop →
        (Tracks (fun _ => b) (fun _ => ρ) ψ (fun h => cutoff (n h))
          (fun _ => slots d.2.1) (fun _ => slots d.2.2) ↔
          Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop) ∧
        ((∃ φ : ℝ → ↥neutral, (∀ h > 0, ‖φ h‖ = 1) ∧
            Tracks (fun _ => b) (fun _ => ρ) φ (fun h => cutoff (n h))
              (fun _ => slots d.2.1) (fun _ => slots d.2.2)) ↔
          Tendsto (fun h => margin h (n h)) (𝓝[>] 0) atTop) := by
  simpa only [TracksAt,Packet.Chart.rawQ_canonical,Packet.Chart.rawP_canonical] using
    sharp b ρ ((Packet.Chart.balanced_iff b ρ u hd).mpr hv)
      (canonical_fades b ρ hx hp) hK

#print axioms sharp
#print axioms vacuum_sharp

end ADM.Quantum.AntiWick.Infinite.Shell
