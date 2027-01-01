import TorusWaveReadDiscrimination

/-! # Admissible pairwise competitors include invariant continuous anti-Wick launch symbols -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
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

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (physical_selfAdjoint)
variable {A : Family} {C : ℝ} {f : Labels → ℝ}

theorem of_symbol (hs : Stable A s) (hf : Continuous f) (hb : ∀ y, |f y| ≤ C)
    (hi : ∀ j, Invariant (AntiWick.Infinite.component j) f)
    (he : ∀ h > 0, (A h).H s = observable f hf.measurable hb hi h) (t : Triad i j k)
    (hp : Pairwise (fun w => f (cornerLabel b ρ i j k d w))) :
    Alternative b ρ s i j k d A := by
  have hm (α : Labels) : Center A s α (f α) := by
    refine ⟨fun _ => f,fun _ => hf.measurable,C,fun _ => hb,fun _ => hi,?_,he⟩
    intro ε hε
    refine ⟨f ⁻¹' Metric.ball (f α) ε,hf.continuousAt (Metric.ball_mem_nhds _ hε),?_⟩
    exact Eventually.of_forall fun _ _ h => by rw [← Real.dist_eq]; exact h
  exact ⟨hs,_,labels_symmetric t b ρ d hi,hp,hm _,hm _⟩

def frozen (f : Labels → ℝ) (hf : Continuous f) (hb : ∀ y, |f y| ≤ C)
    (hi : ∀ j, Invariant (AntiWick.Infinite.component j) f) : Family :=
  fun h => ⟨fun _ => observable f hf.measurable hb hi h,continuous_const,
    fun _ => physical_selfAdjoint _ _ _ _⟩

theorem frozen_alternative (hf : Continuous f) (hb : ∀ y, |f y| ≤ C)
    (hi : ∀ j, Invariant (AntiWick.Infinite.component j) f)
    (t : Triad i j k) (hp : Pairwise (fun w => f (cornerLabel b ρ i j k d w))) :
    Alternative b ρ s i j k d (frozen f hf hb hi) := by
  refine of_symbol ?_ hf hb hi (fun _ _ => rfl) t hp
  intro ε hε
  exact ⟨1,zero_lt_one,fun _ _ _ _ => by simpa [frozen] using hε.le⟩

#print axioms of_symbol
#print axioms frozen_alternative

end ADM.Quantum.TorusAtlas.Clip.WaveRead
