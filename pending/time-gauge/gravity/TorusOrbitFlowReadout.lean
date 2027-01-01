import TorusOrbitFlowPacket

/-! # Propagation of a neutral packet along a classically separated orbit -/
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

open AntiWick.Infinite

/-- Additional hypotheses on the classical reference trajectory. -/
structure Track (T : ℝ) (F : ℝ → Detector) (α : ℝ → Labels) : Prop where
  time : 0 ≤ T
  continuous : ContinuousOn α (Icc (-T) T)
  initial : (F 0).value (α 0) = 0
  separates : Tube T F α

def packetState (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (h t : ℝ) : ↥neutral :=
  clockU (atPlanck β h) ρ w t (ψ h)

theorem packetState_eq {h : ℝ} (hh : 0 < h) (t : ℝ) :
    packetState β ρ w ψ h t =
      (TorusAtlas.Clip.continuum (Packet.Chart.quantumFrame β hh) ρ w).evolve
        ((-4/c)/h) s (s+t) (ψ h) := by
  rw [packetState,clockU,atPlanck_pos β hh,TorusAtlas.Clip.rate,Packet.Chart.quantum_hbar]

theorem packetState_norm (hp : Localized (α 0) ψ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖packetState β ρ w ψ h t‖ = 1 := by
  rw [packetState,LinearIsometryEquiv.norm_map,hp.unit _ hh]

theorem packetState_reading (p : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    {B : Detector} (hc : Continuous B.value) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖(B.dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
       (B.value (α t):ℂ) • packetState β ρ w ψ h t‖) := by
  have hi := p.packet_initial q.time hp q.initial
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖ψ h‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.unit h hh).le
  have hr := p.readout (q.separates.reading q.continuous hc) (atPlanck_width β)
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

def orbitDetector {f : Labels → ℝ} {M : ℝ} (hc : Continuous f)
    (hb : ∀ z, |f z| ≤ M) : Detector where
  value := Packet.orbit f
  measurable := (Packet.orbit_continuous hc).measurable
  cap := M
  bounded := Packet.orbit_bound hb
  invariant := Packet.orbit_invariant hc

theorem packetState_error {h : ℝ} (v : ↥neutral) (hv : ‖v‖ = 1)
    {f : Labels → ℝ} {M : ℝ} (hc : Continuous f) (hb : ∀ z, |f z| ≤ M) (y : Labels) :
    |Packet.husimi v h f - Packet.orbit f y| ≤
      ‖((orbitDetector hc hb).dilate (Real.sqrt h)).act v - (Packet.orbit f y:ℂ) • v‖ := by
  let B := orbitDetector hc hb
  have e := norm_inner_le_norm (𝕜:=ℂ) v
    ((B.dilate (Real.sqrt h)).act v - (Packet.orbit f y:ℂ) • v)
  have hi : (Packet.husimi v h f:ℂ) = ⟪v,(B.dilate (Real.sqrt h)).act v⟫_ℂ := by
    rw [← Packet.husimi_orbit v h hc hb]
    exact Packet.husimi_eq B.value B.measurable B.bounded B.invariant v h
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,one_mul,
    RCLike.ofReal_one,one_pow,mul_one,← hi,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at e
  exact e

/-- The probe need not be invariant or cylindrical. The limit is the
integral over three independent uniform angles at the current reference point. -/
theorem packetState_orbit (p : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    {f : Labels → ℝ} {M : ℝ} (hc : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - Packet.orbit f (α t)) := by
  have hr := packetState_reading p q hp (B:=orbitDetector hc hb) (Packet.orbit_continuous hc)
  intro ε hε
  filter_upwards [hr ε hε,self_mem_nhdsWithin] with h hh he t ht
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) hp (show 0 < h from he) t
  exact (packetState_error _ hv hc hb (α t)).trans_lt ((le_abs_self _).trans_lt (hh t ht))

#print axioms packetState_eq
#print axioms packetState_reading
#print axioms packetState_orbit
end ADM.Quantum.Osgood
