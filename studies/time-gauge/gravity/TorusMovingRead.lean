import TorusMovingPropagation
import TorusMovingMeasure

/-! # One-copy readout of a continuous calibrated function on an Einstein trajectory -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open Osgood.Pair
variable {w : Window u a} {F : Detector} {f : ℝ → ℝ}

def observable (F : Detector) (h : ℝ) : AntiWick.Infinite.End :=
  (F.dilate (sqrt h)).act

theorem selfAdjoint (F : Detector) (h : ℝ) : IsSelfAdjoint (observable F h) :=
  physical_selfAdjoint _ _ _ (F.dilate (sqrt h)).invariant

theorem norm_observable (F : Detector) (h : ℝ) : ‖observable F h‖ ≤ F.cap :=
  physical_norm _ _ (F.dilate (sqrt h)).bounded (F.dilate (sqrt h)).invariant

/-- One finite measurement. The random time and all other estimates are
functions of the very same outcome. -/
def Reads (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (T : ℝ) (γ : ℝ → Input) (F : Detector) (f : ℝ → ℝ) : Prop :=
  (∀ h > 0, Sample.IsPOVM (Sample.measurement (observable F h) (Sample.resolution h))) ∧
  ∀ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ →
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-T) T) → ∀ η : ℝ, 0 < η →
      UniformZero (𝓝[>] 0) T (fun h t =>
        OneShot.failure T f g (observable F h) (Sample.resolution h)
          (packetState β ρ w ψ h t) t η)

theorem Corresponds.reads (p : Corresponds w T ε γ) (hT : 0 ≤ T)
    (hF : Continuous F.value) (hc : F.cap ≤ 1)
    (he : ∀ t, |t| ≤ T → F.value (label β ρ γ t) = f t)
    (hf : ContinuousOn f (Icc (-T) T)) (hm : StrictMonoOn f (Icc (-T) T)) :
    Reads w β ρ T γ F f := by
  obtain ⟨G,_,hp⟩ := p β ρ
  have hn (h : ℝ) : ‖observable F h‖ ≤ 1 := (norm_observable F h).trans hc
  refine ⟨fun h _ => Sample.povm (selfAdjoint F h) (hn h) _,?_⟩
  intro ψ hl
  have hψ := hp ψ hl
  refine (OneShot.measure (Y:=packetState β ρ w ψ) (A:=observable F)
    hT hf hm (fun h _ => selfAdjoint F h) (fun h _ => hn h)
    (fun h hh t _ => hψ.1 h hh t) ?_).2
  intro δ hδ
  filter_upwards [hψ.2.2.2.1 F hF δ hδ] with h hh t ht
  rw [← he t ht]
  exact hh t ht

#print axioms selfAdjoint
#print axioms norm_observable
#print axioms Corresponds.reads

end ADM.Quantum.Motion.Moving
