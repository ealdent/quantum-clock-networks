import TorusOrbitBoundPhysical

/-! # The exact clipping derivative on a neighborhood of the reference data -/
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

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}


theorem clipped_scalar_deriv {r : ℝ} (ha : 0 < a) (hr : r^2 < a^2/4) :
    deriv (single a) r = 1 := by
  have he : single a =ᶠ[𝓝 r] id := by
    filter_upwards [(show Continuous (fun v : ℝ => v^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hr)] with v hv
    exact identity_on ha hv.le v
  rw [he.deriv_eq,deriv_id]

theorem clipped_circle_deriv {v : Plane} (ha : 0 < a) (hr : sqLength v < a^2/4) :
    fderiv ℝ (circularClip a) v = ContinuousLinearMap.id ℝ Plane := by
  have he : circularClip a =ᶠ[𝓝 v] id := by
    filter_upwards [(show Continuous sqLength by unfold sqLength; fun_prop).continuousAt.eventually
      (gt_mem_nhds hr)] with y hy
    exact funext fun _ => identity_on ha hy.le _
  rw [he.fderiv_eq,fderiv_id]

theorem slot_center (hx : ‖x₀‖ ≤ a/4) (i : Site) (k : Fin 2) :
    |(slots x₀).2 i k| ≤ a/4 :=
  (Real.norm_eq_abs _).symm.le.trans
    ((x₀.2.norm_coe_le_norm (idx i k)).trans ((norm_snd_le _).trans hx))

theorem hom_center (hx : ‖x₀‖ ≤ a/4) (g : Fin 5) : |(slots x₀).1 g| ≤ a/4 :=
  (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm x₀.1 g).trans ((norm_fst_le x₀).trans hx))

theorem clipSingle_near (ha : 0 < a) (hx : ‖x₀‖ ≤ a/4) {g : Fin 5}
    (he : |(slots (TorusAtlas.Clip.bound ha x)).1 g - (slots x₀).1 g| < a/16) :
    clipSingle a x g = shearUnit g := by
  have h : (single a (x.1 g))^2 < a^2/8 := clipped_small ha (hom_center hx g) he
  rw [single_recover ha h] at h
  rw [clipSingle,clipped_scalar_deriv ha (by linarith [sq_nonneg a]),one_smul]

theorem waveVector_near (ha : 0 < a) (hx : ‖x₀‖ ≤ a/4)
    (he : ∀ k, |(slots (TorusAtlas.Clip.bound ha x)).2 i k - (slots x₀).2 i k| < a/16) (k : Fin 2) :
    waveVector a x i k = wave i k := by
  have h (b : Fin 2) : (circularClip a (x.2 i) b)^2 < a^2/8 :=
    clipped_small ha (slot_center hx i b) (he b)
  have hv (b : Fin 2) : (x.2 i b)^2 < a^2/8 := by
    have hh := h b
    rw [show circularClip a (x.2 i) b = _ from pair_recover ha h b] at hh
    exact hh
  have hr : sqLength (x.2 i) < a^2/4 := by unfold sqLength; linarith [hv 0,hv 1]
  rw [waveVector,clipLine,clipped_circle_deriv ha hr]
  fin_cases k <;> simp [lineLift,planeAxis]

theorem waveVector_zero (ha : 0 < a) (i : Site) (k : Fin 2) :
    waveVector a 0 i k = wave i k := by
  have hv : sqLength ((0:Slots).2 i) < a^2/4 := by simp [sqLength]; positivity
  rw [waveVector,clipLine,clipped_circle_deriv ha hv]
  fin_cases k <;> simp [lineLift,planeAxis]

theorem clipSingle_zero (ha : 0 < a) (g : Fin 5) :
    clipSingle a 0 g = shearUnit g := by
  rw [clipSingle,clipped_scalar_deriv ha (by simp; positivity),one_smul]

#print axioms clipSingle_near
#print axioms waveVector_near
end ADM.Quantum.Osgood
