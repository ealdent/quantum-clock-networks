import TorusPacketAverage

/-! # Weak convergence on the actual orbit for arbitrary bounded continuous probes -/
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


/-- Three independent uniform angles in [0,2π], using the actual integer
characters. Unexcited coordinates and stabilizers need no special cases. -/
def orbit (f : Labels → ℝ) := circle 0 (circle 1 (circle 2 f))

variable {f : Labels → ℝ} {C : ℝ}

theorem orbit_continuous (hc : Continuous f) : Continuous (orbit f) :=
  circle_continuous _ (circle_continuous _ (circle_continuous _ hc))

theorem orbit_bound (hb : ∀ y, |f y| ≤ C) (y : Labels) : |orbit f y| ≤ C :=
  circle_bound _ (circle_bound _ (circle_bound _ hb)) y

theorem orbit_invariant (hc : Continuous f) (j : I) : Invariant (component j) (orbit f) := by
  fin_cases j
  · exact circle_invariant _ (circle_continuous _ (circle_continuous _ hc))
  · exact circle_preserves _ (circle_invariant _ (circle_continuous _ hc))
  · exact circle_preserves _ (circle_preserves _ (circle_invariant _ hc))

theorem husimi_orbit (x : ↥neutral) (h : ℝ) (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) : husimi x h (orbit f) = husimi x h f := by
  rw [orbit,husimi_circle 0 x h (circle_continuous _ (circle_continuous _ hc))
    (circle_bound _ (circle_bound _ hb)),
    husimi_circle 1 x h (circle_continuous _ hc) (circle_bound _ hb),husimi_circle 2 x h hc hb]

variable {α : Labels} {ψ : ℝ → ↥neutral}

theorem Localized.orbit_limit (hp : Localized α ψ) (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) :
    Tendsto (fun h => husimi (ψ h) h f) (𝓝[>] 0) (𝓝 (orbit f α)) := by
  have hh := hp.husimi_limit (orbit f) (orbit_continuous hc).measurable
    (orbit_bound hb) (orbit_invariant hc) (orbit_continuous hc).continuousAt
  simp only [husimi_orbit _ _ hc hb] at hh
  exact hh

theorem Initialized.orbit_limit (hp : Initialized α ψ) (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ C) :
    Tendsto (fun h => husimi (ψ h) h f) (𝓝[>] 0) (𝓝 (orbit f α)) :=
  hp.localized.orbit_limit hc hb

#print axioms husimi_orbit
#print axioms Initialized.orbit_limit

end ADM.Quantum.AntiWick.Infinite.Packet
