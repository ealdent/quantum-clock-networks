import TorusOrbitFlowCoercive

/-! # Physical orbit limits from vacuum initial data and classical comparison -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open TorusAtlas.Clip (Slots slots bound_hom bound_wave rawQ rawP encode qr sumLabel diffLabel
  sqLength pair single factor radial radial_ge identity_on)
open LatticeCharge (Site idx)
open LatticeAtlas (envelope envelope_pos)
open AntiWick.Infinite


def labels (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (x p : ℝ → Coord) (t : ℝ) := Packet.Chart.canonical β ρ (x t) (p t)

/-- Time continuity of each coefficient suffices. The solution need not
be continuous in the strongest exponentially weighted chart norm. -/
structure ChartTrack (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F : ℝ → Detector) (x p : ℝ → Coord) : Prop where
  time : 0 ≤ T
  interval : T ≤ a
  smallQ : ∀ t, |t| ≤ T → ‖x t‖ ≤ a/4
  smallP : ∀ t, |t| ≤ T → ‖p t‖ ≤ a/4
  position : ContinuousOn (slots ∘ x) (Icc (-T) T)
  momentum : ContinuousOn (slots ∘ p) (Icc (-T) T)
  initial : (F 0).value (labels β ρ x p 0) = 0
  controls : ClippedControl T β ρ w.pos F x p

variable {x p : ℝ → Coord}

theorem ChartTrack.track (q : ChartTrack T β ρ w F x p)
    (h : Comparison T D C β ρ w F G) :
    Track T F (labels β ρ x p) := by
  refine ⟨q.time,?_,q.initial,q.controls.tube q.smallQ q.smallP
    (fun t ht => (h.classical t ht).1)⟩
  have hc := (readCircular_continuous β ρ).comp_continuousOn
    (q.position.prodMk q.momentum)
  simpa only [Function.comp_def,readCircular_slots,labels] using hc

def Propagates (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F : ℝ → Detector) (α : ℝ → Labels) (ψ : ℝ → ↥neutral) : Prop :=
  (∀ h > 0, ∀ t, ‖packetState β ρ w ψ h t‖ = 1) ∧
  Tendsto (fun h => expect ((F 0).dilate (atPlanck β h).unit).act (ψ h))
    (𝓝[>] 0) (𝓝 0) ∧
  Selection T β ρ w F α ψ ∧
  (∀ B : Detector, Continuous B.value → UniformZero (𝓝[>] 0) T (fun h t =>
    ‖(B.dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
      (B.value (α t):ℂ) • packetState β ρ w ψ h t‖)) ∧
  (∀ f : Labels → ℝ, Continuous f → ∀ M : ℝ, (∀ z, |f z| ≤ M) →
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - Packet.orbit f (α t)))

theorem Comparison.propagates (h : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ) :
    Propagates T β ρ w F α ψ :=
  ⟨fun _ hh => packetState_norm hp hh,h.packet_initial q.time hp q.initial,
   h.select q hp,fun _ hc => packetState_reading h q hp hc,
   fun _ hc _ hb => packetState_orbit h q hp hc hb⟩

theorem ChartTrack.inside (q : ChartTrack T β ρ w F x p)
    {t : ℝ} (ht : |t| ≤ T) : Ball s u.t (s+t,x t,p t) := by
  have hts : |s+t-s| ≤ a := by simpa using ht.trans q.interval
  rw [← TorusAtlas.Clip.recover β ρ w (q.smallQ t ht) (q.smallP t ht) (s+t)]
  exact w.inside _ (TorusAtlas.Clip.data_mem β ρ w.pos hts _ _)

theorem ChartTrack.center (q : ChartTrack T β ρ w F x p) :
    Ball s u.t (s,x 0,p 0) := by
  simpa using q.inside (t:=0) (by rw [abs_zero]; exact q.time)

/-- Vacuum data give an exact charge-zero preparation at arbitrary fixed
positive frame widths. The prepared input does not depend on the tests. -/
theorem prepare (h : Comparison T D C β ρ w F G)
    (q : ChartTrack T β ρ w F x p)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0))) :
    ∃ ψ : ℝ → ↥neutral, Initialized (labels β ρ x p 0) ψ ∧
      Propagates T β ρ w F (labels β ρ x p) ψ := by
  obtain ⟨ψ,hψ⟩ := Packet.Chart.prepare β ρ u q.center hv
  exact ⟨ψ,hψ,h.propagates (q.track h) hψ.localized⟩

/-- When the canonical displacement is square summable, use the normalized
projection of the coherent state for the unmodified infinite displacement. -/
theorem fixed (h : Comparison T D C β ρ w F G)
    (q : ChartTrack T β ρ w F x p)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (hs : Packet.SquareSummable (labels β ρ x p 0)) :
    Propagates T β ρ w F (labels β ρ x p) (Packet.Fixed.packet _ hs) :=
  h.propagates (q.track h) (Packet.Chart.fixed β ρ u q.center hv hs)

#print axioms Comparison.propagates
#print axioms prepare
#print axioms fixed
end ADM.Quantum.Osgood
