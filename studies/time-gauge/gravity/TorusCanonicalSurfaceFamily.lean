import TorusCanonicalSurfaceResolves

/-! # Every countable set of clocks shares one physical schedule -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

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


open TorusAtlas.Clip.Boundary (particles)
open ADM.Slice.GraphFlux.ProperNormal
variable {ι : Type} {V : R}

/-- The expansion parameter of the nonlinear carrier chart is fixed
    independently of the labels in the hypotheses. A common chart and
    cutoff schedule work for every pair in a countable family. -/
theorem countable_family [Countable ι] (s : ℝ) (hc : c ≠ 0)
    (ρ : TorusQuantum.Width) (B : ι → Candidate) (k : Spacelike V) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (N : ℝ → ℕ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto P.level (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h * (6 * (P.level h:ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto N (𝓝[>] 0) atTop ∧
      ∀ i j : ι, B i ≠ B j → Resolves P N k (B i) (B j) := by
  obtain ⟨u,a,w,D,P,N,ha,hm,hl,hq,hn,hcal,-⟩ := physical s hc ρ (loadCandidate B k)
  exact ⟨u,a,w,D,P,N,ha,hm,hl,hq,hn,resolves_pair hcal⟩
#print axioms countable_family

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
