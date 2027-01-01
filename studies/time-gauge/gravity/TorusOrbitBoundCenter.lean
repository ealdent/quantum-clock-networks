import TorusOrbitBoundConcrete

/-! # Recovering the physical path from a weakly smooth reference -/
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

open LatticeAtlas (reserve budget coefficient)
open TensorForm (Index)
open TorusAtlas (weakCoord)


def chartQ (s : ℝ) (Z : ℝ → ChartState) (t : ℝ) := (Z (s+t)).2.1
def chartP (s : ℝ) (Z : ℝ → ChartState) (t : ℝ) := (Z (s+t)).2.2

def weakSlots (x : Coord) : Slots :=
  (x.1,fun i k => loss (idx i k) * x.2 (idx i k))

theorem weakSlots_continuous : Continuous weakSlots := by
  refine continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun k => ?_)
  exact continuous_const.mul
    ((BoundedContinuousFunction.evalCLM ℝ (β:=ℝ) (idx i k)).continuous.comp continuous_snd)

theorem weakSlots_weak (x : Coord) : weakSlots (weakCoord x) = slots x := by
  refine Prod.ext rfl (funext fun i => funext fun k => ?_)
  change loss (idx i k) * (x.2 (idx i k) / loss (idx i k)) = _
  rw [mul_div_cancel₀ _ (loss_pos _).ne']
  rfl

theorem Center.slices (h : Center s a Z) (ht : T ≤ a) :
    ContinuousOn (slots ∘ chartQ s Z) (Icc (-T) T) ∧
    ContinuousOn (slots ∘ chartP s Z) (Icc (-T) T) := by
  have he : ContinuousOn (fun t => weaken (Z (s+t))) (Icc (-T) T) := by
    intro t ht'
    have hh : |s+t-s| ≤ a := by simpa using (abs_le.mpr ht').trans ht
    exact ((h.smooth _ hh).continuousAt.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  constructor
  · have hc := weakSlots_continuous.comp_continuousOn he.snd.fst
    change ContinuousOn (fun t => weakSlots (weakCoord (chartQ s Z t))) _
      at hc
    simpa only [weakSlots_weak,Function.comp_def] using hc
  have hc := weakSlots_continuous.comp_continuousOn he.snd.snd
  change ContinuousOn (fun t => weakSlots (weakCoord (chartP s Z t))) _
    at hc
  simpa only [weakSlots_weak,Function.comp_def] using hc

theorem Center.base (h : Center s a Z) (ha : 0 < a) :
    (s,chartQ s Z 0,chartP s Z 0) = Z s := by
  unfold chartQ chartP
  rw [add_zero]
  exact Prod.ext (h.same s (by simpa using ha.le)).symm rfl

theorem Center.initial (h : Center s a Z) (w : Window u a) (r : ℝ) :
    referenceCost u r Z (weaken (s,chartQ s Z 0,chartP s Z 0)) = 0 := by
  rw [h.base w.pos]
  exact h.test_zero physicalMass_zero u r (by simpa using w.pos.le)

#print axioms Center.slices
#print axioms Center.initial
end ADM.Quantum.Osgood
