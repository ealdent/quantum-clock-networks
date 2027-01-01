import TorusCanonicalSurfaceBorn

/-! # One physical apparatus and one schedule for a menu of graph tests -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

variable {ι : Type} {P : Apparatus ρ w D} {N : ℝ → ℕ}

/-- All proposed strengths, reference modes and graph settings share a single
cutoff, even for a countable menu. Uniformity in the menu index holds on finite
subsets. -/
theorem calibrate [Countable ι] (P : Apparatus ρ w D) (q : ι → Trial) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ i, Calibrated P N (q i) := by
  obtain ⟨N,hN,hF⟩ := schedule P (fun p : ι × Bool =>
    if p.2 then (q p.1).detector else (q p.1).standard)
  exact ⟨N,hN,fun i => ⟨hF (i,true),hF (i,false)⟩⟩

theorem menu {q : ι → Trial} (hc : ∀ i, Calibrated P N (q i))
    (L : Finset ι) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ L, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C →
      |probability P (q i) (N h) h β t x r true -
        chance (q i).admissible x (q i).index (q i).test.T (q i).test.F r| < ε :=
  (eventually_all_finset L).mpr fun i _ => (hc i).chance C hK he

/-- Existence in the actual chart. The six added radiative quanta implement
the charge reference. Their common carrier offset times h can tend to zero. -/
theorem physical [Countable ι] (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width) (q : ι → Trial) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (N : ℝ → ℕ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto P.level (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h * (6 * (P.level h:ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto N (𝓝[>] 0) atTop ∧ (∀ i, Calibrated P N (q i)) ∧
      ∀ (L : Finset ι) (C : ℝ) (K : Set Fock.Space) (ε : ℝ), IsCompact K → 0 < ε →
        ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ L, ∀ β : ScaleTT.Frame, Pair.Matched s β →
          ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C →
          |probability P (q i) (N h) h β t x r true -
            chance (q i).admissible x (q i).index (q i).test.T (q i).test.F r| < ε := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨P,hP⟩ := apparatus_exists ρ w D (fun n => 6 * (n:ℝ))
  obtain ⟨N,hN,hF⟩ := calibrate P q
  exact ⟨u,a,w,D,P,N,w.pos,fun _ => rfl,P.schedule.grows,hP,hN,hF,
    fun L C _ _ hK he => menu hF L C hK he⟩

#print axioms calibrate
#print axioms menu
#print axioms physical
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
