import TorusOrbitFlowProducts
import TorusOsgoodRaw

/-! # Jointly continuous detectors and varying-time expectations -/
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

theorem Track.joint (q : Track T F α)
    (hc : Continuous (fun x : ℝ × Labels => (U x.1).value x.2))
    {M : ℝ} (hb : ∀ t z, |(U t).value z| ≤ M) :
    Reading T F U (fun t => (U t).value (α t)) := by
  constructor
  · exact ⟨M+M,fun t _ z => (abs_sub _ _).trans (add_le_add (hb t z) (hb t _))⟩
  intro ε hε
  have hs := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk q.continuous)
  have hu := hs.uniformContinuousAt_of_continuousAt _ (fun _ _ => hc.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨V,hV,W,hW,he⟩ := entourageProd_subset hu
  obtain ⟨S,r,hr,ht⟩ := finite_coordinates hW
  obtain ⟨δ,hδ,hd⟩ := q.separates S r hr
  refine ⟨δ,hδ,fun t ht' z hz => ?_⟩
  obtain ⟨θ,hθ⟩ := hd t ht' z hz
  have h₁ : dist ((U t).value (α t)) ((U t).value (shiftLabel θ z)) < ε :=
    he (a:=((t,α t),(t,shiftLabel θ z))) ⟨refl_mem_uniformity hV,ht _ _ hθ⟩ ⟨t,abs_le.mp ht',rfl⟩
  rw [Detector.shift,dist_comm,Real.dist_eq] at h₁
  exact h₁.le

theorem expect_centered (A : End) {v : ↥neutral} (hv : ‖v‖ = 1) (r : ℝ) :
    |expect A v - r| ≤ ‖A v - (r:ℂ) • v‖ := by
  have e := norm_inner_le_norm (𝕜:=ℂ) v (A v - (r:ℂ) • v)
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,one_mul,
    RCLike.ofReal_one,one_pow,mul_one] at e
  exact (Complex.abs_re_le_norm _).trans e

def average (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : ℝ → ↥neutral) (U : ℝ → Detector) (h t : ℝ) : ℝ :=
  expect ((U t).dilate (atPlanck β h).unit).act (packetState β ρ w ψ h t)

theorem Comparison.average_limit (p : Comparison T D C β ρ w F G)
    (q : Track T F α) (hp : Localized (α 0) ψ)
    (hc : Continuous (fun x : ℝ × Labels => (U x.1).value x.2))
    {M : ℝ} (hb : ∀ t z, |(U t).value z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t => average β ρ w ψ U h t - (U t).value (α t)) := by
  have hi := p.packet_initial q.time hp q.initial
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖ψ h‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hp.unit h hh).le
  have hl := p.readout (q.joint hc hb) (atPlanck_width β) (atPlanck_limit β) hn hi
  intro ε hε
  filter_upwards [hl ε hε,self_mem_nhdsWithin] with h hh he t ht
  specialize hh t ht
  rw [← (clockU (atPlanck β h) ρ w t).norm_map, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply] at hh
  exact (expect_centered _ (packetState_norm (β:=β) (ρ:=ρ) (w:=w) hp he t) _).trans_lt
    ((le_abs_self _).trans_lt hh)

#print axioms Track.joint
#print axioms Comparison.average_limit
end ADM.Quantum.Osgood
