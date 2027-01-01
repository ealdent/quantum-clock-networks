import TorusOrbitBoundEnergy

/-! # Neutral packets and simultaneous sharp localization -/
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

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open AntiWick.Infinite
theorem Barrier.packet_initial (p : Barrier T D C β ρ w F)
    {z : Labels} (ht : 0 ≤ T) (hp : Localized z ψ) (hz : (F 0).value z = 0) :
    Tendsto (fun h => expect ((F 0).dilate (atPlanck β h).unit).act (ψ h))
      (𝓝[>] 0) (𝓝 0) := by
  have e := hp.husimi_limit _ (F 0).measurable (F 0).bounded (F 0).invariant
    (p.target_continuous (t:=0) (by rwa [abs_zero])).continuousAt
  rw [hz] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [atPlanck_pos β (show 0 < h from hh)]
  exact (husimi_expect (F 0) h _).symm

theorem Barrier.select (p : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ) : Selection T β ρ w F α ψ := by
  let J := 𝓝[>] (0:ℝ)
  let H := fun h => (F 0).dilate (atPlanck β h).unit
  have hi := p.packet_initial q.time hp q.initial
  have h₀ := p.nonneg 0 (by rw [abs_zero]; exact q.time)
  obtain ⟨ε,hε,hs,hq⟩ := shrinking_scale hi (atPlanck_limit β) (fun h => (atPlanck β h).hbar_pos)
  have hn : ∀ h z, 0 ≤ (H h).value z := fun h z => h₀ ((atPlanck β h).unit • z)
  have hv : ∀ᶠ h in J, ‖ψ h‖ = 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hp.unit h hh
  have hg (h : ℝ) (hh : 0 < h) : gate F ε h = ((H h).sharp (ε h)).act := by
    unfold H
    rw [atPlanck_pos β hh]
    rfl
  refine ⟨ε,hε,hs,?_,?_,fun B hc => ?_⟩
  · have hb := hq.sqrt
    rw [Real.sqrt_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hv,self_mem_nhdsWithin] with h hh he
    rw [hg h he]
    have e := Real.sqrt_le_sqrt ((H h).sharp_error (hε h) (hn h) hh.le)
    rwa [Real.sqrt_sq (norm_nonneg _)] at e
  · have e := sharp_full (Eventually.of_forall hε) (Eventually.of_forall hn) hv hq
    refine e.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hg h hh]
  · have e := p.localized (q.separates.reading q.continuous hc) q.time (atPlanck_width β)
      (atPlanck_limit β) (sharp_window (F 0) hs (Eventually.of_forall fun h => (hε h).le))
    intro r hr
    filter_upwards [self_mem_nhdsWithin,e r hr] with h hh he t ht
    rw [hg h hh]
    exact he t ht

theorem Barrier.packet_reading (p : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    {B : Detector} (hc : Continuous B.value) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖(B.dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
       (B.value (α t):ℂ) • packetState β ρ w ψ h t‖) := by
  have hi := p.packet_initial q.time hp q.initial
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖ψ h‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.unit h hh).le
  have hr := p.readout (q.separates.reading q.continuous hc) q.time (atPlanck_width β)
    (atPlanck_limit β) hn hi
  intro ε hε
  filter_upwards [hr ε hε,self_mem_nhdsWithin] with h hh he t ht
  have e : (atPlanck β h).unit = Real.sqrt h := by
    rw [atPlanck_pos β (show 0 < h from he)]
    rfl
  specialize hh t ht
  rw [e,← (clockU (atPlanck β h) ρ w t).norm_map, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh

theorem Barrier.packet_orbit (p : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    {f : Labels → ℝ} {M : ℝ} (hc : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - Packet.orbit f (α t)) := by
  have hr := Barrier.packet_reading p q hp (B:=orbitDetector hc hb) (Packet.orbit_continuous hc)
  intro ε hε
  filter_upwards [hr ε hε,self_mem_nhdsWithin] with h hh he t ht
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) hp (show 0 < h from he) t
  exact (packetState_error _ hv hc hb (α t)).trans_lt ((le_abs_self _).trans_lt (hh t ht))

theorem Barrier.propagates (h : Barrier T D C β ρ w F)
    (q : Track T F α) (hp : Localized (α 0) ψ) :
    Propagates T β ρ w F α ψ :=
  ⟨fun _ hh => packetState_norm hp hh,h.packet_initial q.time hp q.initial,
   h.select q hp,fun _ hc => Barrier.packet_reading h q hp hc,
   fun _ hc _ hb => Barrier.packet_orbit h q hp hc hb⟩

#print axioms Barrier.propagates
end ADM.Quantum.Osgood
