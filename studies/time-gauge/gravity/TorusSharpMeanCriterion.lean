import TorusSharpRaw
import TorusSharpRefined

/-! # The exact additional initial preparation condition for a sharp geometry -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

private theorem at_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (hh : 0 < h) : packetState β ρ w ψ h 0 = ψ h := by
  rw [← U_eq_packet β ρ w hh,Path.U_self,ContinuousLinearMap.one_apply]

theorem tracks_number (hs : SharpTracks T γ ρ (packetState β ρ w ψ)) :
    NumberFinite ψ := by
  intro h hh i
  obtain ⟨⟨v,hv,_⟩,⟨y,hy,_⟩⟩ := hs i
  have hx := hv h hh 0
  have hz := hy h hh 0
  rw [at_zero β ρ w ψ hh] at hx hz
  exact count_of_graph hh hx hz

theorem tracks_centered (hT : 0 ≤ T)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ)
    (hs : SharpTracks T γ ρ (packetState β ρ w ψ)) (i : Fin 5) :
    Tendsto (fun h => moment i h (label β ρ γ 0 (mode i)) (ψ h)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [self_mem_nhdsWithin,hs.husimi hp.1 β i δ hd] with h hh hl
  have h0 := hl 0 (by simpa using hT)
  rw [at_zero β ρ w ψ hh] at h0
  rw [Real.dist_eq,sub_zero]
  exact h0

theorem mean_iff (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hp : Localized (label β ρ γ 0) ψ) :
    SharpTracks T γ ρ (packetState β ρ w ψ) ↔ NoExcess (label β ρ γ 0) ψ := by
  obtain ⟨_,_,hw⟩ := hc β ρ
  have hd := hw ψ hp
  constructor
  · intro hs
    refine (exact_iff hp (tracks_number hs)).mpr (tendsto_finset_sum _ ?_)
    exact fun i _ => count_limit hp.unit (fun h hh => tracks_number hs h hh i)
      (tracks_centered q.time hd hs i)
  · intro hn i
    obtain ⟨y,z,hg,hy,hz⟩ := hn.launch hp i
    constructor
    · exact tracks_of_initial (y₀:=y) q.time
        (fun _ hh => evolves_Q β ρ w hh i)
        (fun _ ht => (velocityQ_deriv β ρ w i q ht).differentiableAt)
        (velocityQ_limit i q hd) (fun h hh => (hg h hh).1) hy
    · exact tracks_of_initial (y₀:=z) q.time
        (fun _ hh => evolves_P β ρ w hh i)
        (fun _ ht => (velocityP_deriv β ρ w i q ht).differentiableAt)
        (velocityP_limit i q hd) (fun h hh => (hg h hh).2) hz
#print axioms tracks_number
#print axioms tracks_centered
#print axioms mean_iff

end ADM.Quantum.Sharp.Free
