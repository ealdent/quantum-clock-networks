import TorusSharpResidual
import TorusSharpLaunch

/-! # Sharp semiclassical evolution on every initialized moving Einstein packet -/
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

open Osgood (UniformZero Propagates)
open AntiWick.Infinite.Packet (Initialized)
variable {L : ℝ → Op D} {d f : ℝ → ℝ} {V : ℝ → Detector}
  {γ : ℝ → Input} {ψ : ℝ → ↥neutral} {Y : ℝ → ℝ → ↥neutral}
variable {F : ℝ → Detector}

theorem along_exists (he : ∀ h > 0, Evolves (path β ρ w h) h⁻¹ (L h) (d h) (rate V h))
    {y₀ : ℝ → ↥neutral} (h₀ : ∀ h > 0, Scaled (L h) (d h) (ψ h) (y₀ h)) :
    ∃ Y, Along L d (packetState β ρ w ψ) Y ∧ ∀ h > 0, Y h 0 = y₀ h := by
  choose! Y hy hz using fun h (hh : 0 < h) => (he h hh).advance 0 (h₀ h hh)
  refine ⟨Y,?_,hy⟩
  intro h hh t
  rw [← U_eq_packet β ρ w hh]
  exact (hz h hh t).1

/-- One family of graph values, independent of any chosen classical trajectory. -/
def Tracks (L : ℝ → Op D) (d : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ)
    (X : ℝ → ℝ → ↥neutral) :=
  ∃ Y, Along L d X Y ∧ Concentrates T f X Y

theorem tracks_of_initial (hT : 0 ≤ T)
    (he : ∀ h > 0, Evolves (path β ρ w h) h⁻¹ (L h) (d h) (rate V h))
    (hd : ∀ t, |t| ≤ T → DifferentiableAt ℝ f t)
    (hv : UniformZero (𝓝[>] 0) T (fun h t =>
      ‖rate V h t (packetState β ρ w ψ h t) -
        Complex.ofReal (deriv f t) • packetState β ρ w ψ h t‖))
    {y₀ : ℝ → ↥neutral} (h₀ : ∀ h > 0, Scaled (L h) (d h) (ψ h) (y₀ h))
    (hi : Tendsto (fun h => ‖y₀ h - (f 0:ℂ) • ψ h‖) (𝓝[>] 0) (𝓝 0)) :
    Tracks L d T f (packetState β ρ w ψ) := by
  obtain ⟨Y,hy,hz⟩ := along_exists he h₀
  refine ⟨Y,hy,(residual_iff hT (residual hT he hd hv hy)).mpr (hi.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [hz h hh]

def qScale (ρ : TorusQuantum.Width) := positionScale ρ
def pScale (ρ : TorusQuantum.Width) := fun h => (positionScale ρ h)⁻¹

def SharpTracks (T : ℝ) (γ : ℝ → Input) (ρ : TorusQuantum.Width)
    (X : ℝ → ℝ → ↥neutral) :=
  ∀ i : Fin 5,
    Tracks (fun _ => Q i) (qScale ρ) T (fun t => (γ t).2.1.1 i) X ∧
    Tracks (fun h => P h i) (pScale ρ) T (fun t => (γ t).2.2.1 i) X

theorem packet_tracks (q : Segment u a T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ) :
    SharpTracks T γ ρ (packetState β ρ w ψ) := by
  intro i
  obtain ⟨q₀,p₀,hg,hq,hp'⟩ := chart_initialized hi i
  constructor
  · refine tracks_of_initial (y₀:=fun h => (positionScale ρ h:ℂ) • q₀ h) q.time
      (fun _ hh => evolves_Q β ρ w hh i)
      (fun _ ht => (velocityQ_deriv β ρ w i q ht).differentiableAt)
      (velocityQ_limit i q hp) ?_ hq
    intro h hh
    exact (scaled_iff (scale_pos ρ hh).ne').mpr ⟨q₀ h,(hg h hh).1,rfl⟩
  · refine tracks_of_initial (y₀:=fun h => (positionScale ρ h:ℂ)⁻¹ • p₀ h) q.time
      (fun _ hh => evolves_P β ρ w hh i)
      (fun _ ht => (velocityP_deriv β ρ w i q ht).differentiableAt)
      (velocityP_limit i q hp) ?_ hp'
    intro h hh
    exact (scaled_iff (inv_ne_zero (scale_pos ρ hh).ne')).mpr
      ⟨p₀ h,(hg h hh).2,by rw [Complex.ofReal_inv]⟩

open Motion.Moving (Corresponds)

theorem sharp_tracks (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) :
    SharpTracks T γ ρ (packetState β ρ w ψ) := by
  obtain ⟨_,_,hp⟩ := hc β ρ
  exact packet_tracks q hi (hp ψ hi.localized)

#print axioms along_exists
#print axioms tracks_of_initial
#print axioms packet_tracks
#print axioms sharp_tracks

end ADM.Quantum.Sharp.Free
