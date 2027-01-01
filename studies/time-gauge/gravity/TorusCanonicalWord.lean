import TorusCanonicalWordScope
import TorusCanonicalWordFamily
/-! # One nonlinear installation for arbitrary graph tests and coherent words -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


open HJ.Flow (hubble)

variable {M : ℝ → ℕ}

/-- This is a statement about one fixed installation. Source settings,
    word strengths and the reference phase remain experimental inputs. -/
structure Deployed (P : Apparatus ρ w D) (N M : ℝ → ℕ) : Prop where
  cap : Tendsto N (𝓝[>] 0) atTop
  budget : Tendsto M (𝓝[>] 0) atTop
  sources : Uniform P N
  paths : Capacity P N M

theorem Deployed.resolve (hD : Deployed P N M) {ι : Type} (B : ι → Candidate)
    {V : R} (k : Spacelike V) :
    ∀ i j, B i ≠ B j → Resolves P N k (B i) (B j) :=
  resolves_pair (B:=B) (k:=k) (fun _ => hD.sources.calibrated _)

theorem Deployed.horizon (hD : Deployed P N M) {c₀ : ℝ} {V : R}
    (hc : 0 < hubble c₀) (k : Spacelike V) :
    ∃ q : Menu c₀, ∃ T : ℝ, HorizonTest P N M hc k q T :=
  hD.paths.horizon hD.budget hc k

/-- Arbitrary reserve or apparatus. -/
theorem deploy (P : Apparatus ρ w D) :
    ∃ N M : ℝ → ℕ, Deployed P N M := by
  obtain ⟨N,hN,hU⟩ := uniform_sources P
  obtain ⟨M,hM,hC⟩ := hU.capacity
  exact ⟨N,M,hN,hM,hU,hC⟩

/-- The six-graviton realization. No spacelike test graph, epoch, lag,
    compact set of launch vectors, or tolerance is used to choose this apparatus. -/
theorem physical_words (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (N M : ℝ → ℕ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto P.level (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h * (6 * (P.level h:ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      Deployed P N M := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨P,hP⟩ := apparatus_exists ρ w D (fun n => 6 * (n:ℝ))
  obtain ⟨N,M,hD⟩ := deploy P
  exact ⟨u,a,w,D,P,N,M,w.pos,fun _ => rfl,P.schedule.grows,hP,hD⟩

#print axioms Deployed.resolve
#print axioms Deployed.horizon
#print axioms deploy
#print axioms physical_words

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
