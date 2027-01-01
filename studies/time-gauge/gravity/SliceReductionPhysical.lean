import SliceReductionDetect

/-! # Separated full metric readings detected on the physical subspace -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}
variable {P : ℝ → X → Op F} {b : ℝ}
open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral Space End)
open NeutralPoint (evolved)
open ContinuousMeter (SmoothFamily Readout)
open Events (reading Tested Local)
open TorusSpace (axis)
variable {s c₀ a h : ℝ} {u : Atlas s c₀}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
open NeutralPoint (T_fixed T_range evolvedFull_covariant evolvedFull_selfAdjoint
  evolvedFull siteVelocity evolvedFull_deriv)
set_option synthInstance.maxHeartbeats 420000
set_option maxHeartbeats 2200000

/-- For fixed h, the same neutral input and two fixed sites detect the full
commutator at every sufficiently close unequal time. Constants C,K,D can all
be chosen before taking the small-Planck limit. -/
theorem neutral_witness (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C K D : ℝ, 0 < C ∧ 0 < K ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {r : ℝ}, |r| < D → ∀ y : X,
      Detected neutral.subtypeₗᵢ (fun z => evolvedFull β ρ w h r z 0 1)
      (siteVelocity β ρ w h r y 0 1) (fun t => evolvedFull β ρ w h t y 0 1) y r h C K := by
  obtain ⟨c,D,hc,hD,hs⟩ := response w hb β ρ
  obtain ⟨M,hm,hA⟩ := NeutralPoint.pointFull_uniform w 0 1
  obtain ⟨N,hn,hB⟩ := NeutralPoint.siteVelocity_bound w 0 1
  refine ⟨c,c/(8*M*N+c)/(4*π)^3,min D a,hc,by positivity,lt_min hD w.pos,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h g hh hu r hr y
  obtain ⟨hr',ha⟩ := lt_min_iff.mp hr
  exact velocity_witness g hc hh (show h < 1 from hu).le hr' ha y hm hn
    (fun z => (hA β ρ h r z).2) (hB β ρ h r y hh (show h < 1 from hu).le)
#print axioms neutral_witness

end Reduction

end ADM.Slice
