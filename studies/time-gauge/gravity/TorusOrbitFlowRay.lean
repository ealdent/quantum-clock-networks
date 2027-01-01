import TorusOrbitFlowWave

/-! # The saturation is invisible to every finite directional derivative -/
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
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas (wave tone tone_apply)
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
open TorusAtlas.Clip (slots unchanged bound slots_injective encode qr)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq)
variable {d : TorusAtlas.State}

theorem line_identity (ha : 0 < a) {q : Coord} (hq : ‖q‖ ≤ a/4) (y : Coord) :
    ∀ᶠ l in 𝓝 (0:ℝ), TorusAtlas.Clip.bound ha (slots (q + l • y)) = q + l • y := by
  have hc : Continuous (fun l : ℝ => ‖q + l • y‖) := by fun_prop
  have h₀ : ‖q + (0:ℝ) • y‖ < a/3 := by simp; linarith
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with l hl
  let m := q + l • y
  have hm : ‖m‖ ≤ a/3 := hl.le
  apply slots_injective
  apply unchanged
  have eq : ∀ i : TensorForm.Index, (m.2 i)^2 ≤ (a/3)^2 := by
    intro i
    have h := (m.2.norm_coe_le_norm i).trans ((norm_snd_le _).trans hm)
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  constructor
  · intro g
    have h := (norm_le_pi_norm m.1 g).trans ((norm_fst_le _).trans hm)
    rw [Real.norm_eq_abs] at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    change (m.1 g)^2 ≤ a^2/4
    nlinarith [sq_nonneg a]
  · intro j
    change (m.2 (idx j 0))^2 + (m.2 (idx j 1))^2 ≤ a^2/4
    nlinarith [eq (idx j 0),eq (idx j 1),sq_nonneg a]

theorem chart_energy_germ (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (y v : Coord) :
    (fun l : ℝ => (clockK (unitFrame β) ρ w t).value
      (labels β ρ x p t + l • canonical β ρ y v)) =ᶠ[𝓝 0]
    (fun l => (-4/c) * u.H ((s+t,x t,p t) + l • ((0,y,v) : TorusAtlas.State))) := by
  filter_upwards [line_identity w.pos (q.smallQ t ht) y,
    line_identity w.pos (q.smallP t ht) v] with l hq hp
  dsimp only [labels]
  rw [unit_clock_value,← canonical_add,TorusAtlas.Clip.time_eq
    (show |s+t-s| ≤ a by simpa using ht.trans q.interval)]
  unfold TorusAtlas.Clip.data
  rw [Packet.Chart.rawQ_canonical,Packet.Chart.rawP_canonical,hq,hp]
  simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]

#print axioms line_identity
#print axioms chart_energy_germ
end ADM.Quantum.Osgood
