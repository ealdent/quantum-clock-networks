import TorusOrbitBoundRates

/-! # The same block of the clip is seen by every larger cylinder -/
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
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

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

theorem stage_axis (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) (i : Mode R) (v : ℂ) :
    HasDerivAt (fun l : ℝ => stage β ρ w R t (z ∘ embed R + l • axis i v))
      (weaken (rawDirection β ρ a z (embed R i) v)) 0 := by
  have h := raw_axis β ρ w t z (embed R i) v
  have hh := (weaken.comp (cutoff R)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  rw [ContinuousLinearMap.comp_apply,raw_retained] at hh
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have he : (z + r • axis (embed R i) v) ∘ embed R = z ∘ embed R + r • axis i v := by
    have hk := put_comp (embed R) z (z ∘ embed R + r • axis i v)
    rw [put_axis,put_self] at hk
    exact hk
  dsimp only
  rw [← he,stage_apply]
  rfl

theorem test_axis (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ a) (he : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y)
    (z : Labels) (i : Mode R) (v : ℂ) :
    fderiv ℝ (e ∘ stage β ρ w R t) (z ∘ embed R) (axis i v) =
      energyJet e (weaken (cutoff R (rawState β ρ w t z)))
        (rawDirection β ρ a z (embed R i) v) := by
  have hs := stage_axis β ρ w t z i v
  obtain ⟨A,hA⟩ := sample_cap β ρ w.pos R
  have h : Differentiable ℝ (e ∘ stage β ρ w R t) := fun x =>
    ((he _ (stage_inside β ρ w R ht x)).differentiableAt (by norm_num)).comp x
      ((hA.shift _).diff (mem_univ _))
  have he' : HasFDerivAt e (fderiv ℝ e (weaken (cutoff R (rawState β ρ w t z))))
      (stage β ρ w R t (z ∘ embed R + (0:ℝ) • axis i v)) := by
    rw [zero_smul,add_zero,rawState,← stage_apply]
    exact ((he _ (stage_inside β ρ w R ht _)).differentiableAt (by norm_num)).hasFDerivAt
  rw [energyJet,ContinuousLinearMap.comp_apply]
  exact (axis_deriv h _ (axis i v)).unique (he'.comp_hasDerivAt (0:ℝ) hs)

#print axioms test_axis
end ADM.Quantum.Osgood
