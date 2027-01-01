import SliceOrbitNoiseCost
import SliceAdmissibleTorusClass
import SliceAdmissibleSpatial

/-! # One fixed history measurement on all embedded torus lifts -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}
open ContinuousLinearMap Leak ContinuousMeter LocalAction LocalAction.Torus Lorentz
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


/-- The scale mark is dictated by the horizontal metric. The later statistic
can be any continuous function of the same history label. -/
theorem history (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < Motion.Readout.speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T →
    ∀ {F : Ω → Frame} {D : ContinuousMeter.Readout Ω E}
      (H : SmoothFamily F) (hp : Periodic F spatial) (_ξ₀ : Ω)
      (ha : horizontal 0 ∈ EU F spatial),
      Paired (EU F spatial) F D h → ∀ m : Marks (EU F spatial) F D h,
      m.Exact → ∀ (J : ↥neutral →ₗᵢ[ℂ] E) (g : C(Ω,ℝ)),
      Cost J a ρ j h p (L*|t|) (future β ρ w j h t)
        (D.avg (scaled H hp ha.1.2.2 a j)) (D.avg g) := by
  filter_upwards [detection q w hb β ρ hL] with h hd t ht F D H hp ξ₀ ha hp' m hm J g
  have he := (EU.classify H hp ξ₀ hd.1.ne' hp' m).mp hm
  exact (hd.2 t ht).1.cost J w.pos hd.1 (D.self _) (D.self _)
    (LocalAction.Sharp.commutes H hp ha.1.2.2 he EU.mobile ha a j g)
#print axioms history

end Kick

end ADM.Slice
