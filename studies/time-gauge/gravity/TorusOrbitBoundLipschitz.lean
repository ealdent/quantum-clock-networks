import TorusOrbitBoundVariation

/-! # Uniform Lipschitz constants from the exact smooth gauge -/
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

variable {e : ChartState → ℝ} {d : ChartState}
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

open TorusAtlas.Clip (compact_subset domain_iff)
variable {r : ℝ} {z y : ChartState} {Z : ℝ → ChartState}


variable {U₀ : Coord → ℝ}

open TorusAtlas (Gauge gauge_exists read)
open TorusSpace (eval)
open TorusAtlas.Smooth (fold_cell fundamental readout_bound)
open TorusAtlas.Project (readout)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)


theorem chart_lipschitz (w : Window u a) {f : ChartState × Point → ℝ}
    (h : ∀ {d}, Ball s u.t d → ∀ t, AnalyticAt ℝ f (d,t)) :
    ∃ B ≥ 0, ∀ d ∈ compactSet s a, ∀ z ∈ compactSet s a, ∀ y ∈ fundamental,
      |f (d,y) - f (z,y)| ≤ B * ‖d-z‖ := by
  have hc : Convex ℝ (compactSet s a) :=
    ((convex_closedBall ((s,0,0):ChartState) a).linear_image weaken.toLinearMap).closure
  have hK : Convex ℝ (compactSet s a ×ˢ fundamental) := hc.prod (convex_Icc _ _)
  have hr : ∀ p ∈ (compactSet s a ×ˢ fundamental), AnalyticAt ℝ f p :=
    fun p hp => h (w.inside _ (compact_subset s a hp.1)) p.2
  have hf : ContinuousOn (fderiv ℝ f) (compactSet s a ×ˢ fundamental) :=
    fun _ hp => (hr _ hp).fderiv.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((compact s a).prod (show IsCompact fundamental from isCompact_Icc)).exists_bound_of_continuousOn (f:=fderiv ℝ f) hf
  refine ⟨|B|,abs_nonneg _,fun d hd z hz y hy => ?_⟩
  have he := hK.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hr p hp).differentiableAt) hB (show (z,y) ∈ _ from ⟨hz,hy⟩)
      (show (d,y) ∈ _ from ⟨hd,hy⟩)
  rw [Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

theorem mode_lipschitz (w : Window u a) {A : ChartState → Tensor TorusSpace.R}
    (h : ∀ {d}, Ball s u.t d → ∀ i j x, AnalyticAt ℝ (read A i j) (d,x)) :
    ∃ B ≥ 0, ∀ d ∈ compactSet s a, ∀ z ∈ compactSet s a, ∀ i,
      |readout (A d) i - readout (A z) i| ≤ B * ‖d-z‖ := by
  choose B hB he using fun i j => chart_lipschitz w
    (f:=read A i j) (fun hd x => h hd i j x)
  refine ⟨∑ i, ∑ j, 2 * B i j,Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg zero_le_two (hB i j),fun d hd z hz k => ?_⟩
  have hm (i j : I) (x : Point) :
      |eval x ((A d - A z) i j)| ≤ B i j * ‖d-z‖ := by
    obtain ⟨y,hy,ey⟩ := fold_cell x
    rw [← ey,Pi.sub_apply,Pi.sub_apply,map_sub]
    exact he i j d hd z hz y hy
  have hm' : readout (A d - A z) k = readout (A d) k - readout (A z) k := by
    simp only [readout,pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,map_sub]
  rw [← hm']
  refine (readout_bound hm k).trans_eq ?_
  simp only [Finset.sum_mul,mul_assoc]

#print axioms mode_lipschitz
end ADM.Quantum.Osgood
