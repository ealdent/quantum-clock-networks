import TorusCanonicalWordSchedule
import TorusCanonicalSurfaceFamily
/-! # Uncountable families share a cap sequence -/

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


/-- The schedule is fixed before the two candidate programs are supplied. -/
theorem installation (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (N : ℝ → ℕ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto P.level (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h * (6 * (P.level h:ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto N (𝓝[>] 0) atTop ∧ ∀ b : Trial, Calibrated P N b := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨P,hP⟩ := apparatus_exists ρ w D (fun n => 6 * (n:ℝ))
  obtain ⟨N,hN,hF⟩ := all_trials P
  exact ⟨u,a,w,D,P,N,w.pos,fun _ => rfl,P.schedule.grows,hP,hN,hF⟩

/-- All candidate families and all reference graphs, with the quantifier
    over sufficiently small h kept inside each pair of distinct candidates. -/
theorem arbitrary_family (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (N : ℝ → ℕ),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto P.level (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h * (6 * (P.level h:ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto N (𝓝[>] 0) atTop ∧ (∀ b : Trial, Calibrated P N b) ∧
      ∀ {ι : Type} (B : ι → Candidate) {V : R} (k : Spacelike V),
      ∀ i j : ι, B i ≠ B j → Resolves P N k (B i) (B j) := by
  obtain ⟨u,a,w,D,P,N,ha,hm,hl,hq,hn,hcal⟩ := installation s hc ρ
  refine ⟨u,a,w,D,P,N,ha,hm,hl,hq,hn,hcal,?_⟩
  intro ι B V k
  exact resolves_pair (B:=B) (k:=k) (fun z => hcal _)

#print axioms installation
#print axioms arbitrary_family

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
