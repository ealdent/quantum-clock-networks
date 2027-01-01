import TorusPacketSupport

/-! # Semiclassical preparation on the translation-neutral torus Fock space

Use the projected coherent state itself when the classical label belongs
to ℓ². Otherwise use finite-support centers selected by one diagonal limit.
The preparation precedes the choice of measured functions or mode cutoffs.
-/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


variable {α : Labels}

/-- A single family for every balanced center. -/
def launch (α : Labels) (hb : Balanced α) (h : ℝ) : ↥neutral := by
  classical
  exact if ha : SquareSummable α then Fixed.packet α ha h
    else Classical.choose hb.initialize h

theorem launch_fixed (hb : Balanced α) (ha : SquareSummable α) :
    launch α hb = Fixed.packet α ha := by
  funext h
  simp [launch,ha]

theorem launch_finite (hb : Balanced α) (ha : ¬ SquareSummable α) :
    Initialized α (launch α hb) := by
  have he : launch α hb = Classical.choose hb.initialize := by
    funext h
    simp [launch,ha]
  rw [he]
  exact Classical.choose_spec hb.initialize

theorem launch_localized (hb : Balanced α) : Localized α (launch α hb) := by
  by_cases ha : SquareSummable α
  · rw [launch_fixed hb ha]
    exact Fixed.localized ha hb
  · exact (launch_finite hb ha).localized

namespace Chart
open TorusAtlas (Coord Atlas)
open TorusAtlas.Clip (Window energy)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

/-- Within the unchanged part of the chart, every exact vacuum solution
gives unit physical states with the stated orbital law. For each trial scale,
the classical energy is read on the same initial vector. The finite mode
cutoff can tend to infinity at any rate compared with h decreasing to zero.
No evolution of that vector is asserted here. -/
theorem einstein (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (hd : TorusAtlas.Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (hx : ‖d.2.1‖ ≤ a/4) (hp : ‖d.2.2‖ ≤ a/4) :
    let z := canonical b ρ d.2.1 d.2.2
    let ψ := launch z ((balanced_iff b ρ u hd).mpr hv)
    (∀ h > 0, ‖ψ h‖ = 1) ∧
    (∀ (f : Packet.Labels → ℝ), Continuous f → ∀ C : ℝ, (∀ y, |f y| ≤ C) →
      Tendsto (fun h => husimi (ψ h) h f) (𝓝[>] 0) (𝓝 (orbit f z))) ∧
    (∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (r : ℝ), |r-s| ≤ a →
      ‖energy (quantumFrame b hh) ρ ha r (ψ h) - (u.H (r,d.2) : ℂ) • ψ h‖ < ε) ∧
    (∀ ε > 0, ∀ᶠ w : ℝ × Finset Site in 𝓝[>] 0 ×ˢ atTop, ∀ (hh : 0 < w.1) (r : ℝ),
      |r-s| ≤ a → ‖TorusAtlas.Clip.finite (quantumFrame b hh) ρ ha w.2 r (ψ w.1) -
        (u.H (r,d.2) : ℂ) • ψ w.1‖ < ε) := by
  have hl := launch_localized ((balanced_iff b ρ u hd).mpr hv)
  exact ⟨hl.unit,fun _ hc _ hC => hl.orbit_limit hc hC,
    uniform b ρ ha hx hp hl,uniform_cutoffs b ρ ha hx hp hl⟩

#print axioms launch_localized
#print axioms einstein

end Chart

end ADM.Quantum.AntiWick.Infinite.Packet
