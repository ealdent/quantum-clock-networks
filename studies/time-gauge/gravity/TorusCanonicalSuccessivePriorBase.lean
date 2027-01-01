import TorusCanonicalSuccessiveConcentration
/-! # A joint prior on interventions, which may be correlated -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open MeasureTheory
open scoped Classical

variable {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}

theorem sample_continuous (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (l v : ℝ) (x : Fock.Space)
    (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)) :
    Continuous (fun z : Reading a × Reading a => sample R n q d y h β z.1 z.2 l v x B S) := by
  let A := continuum (atPlanck β h) ρ w
  let κ := TorusAtlas.Clip.rate (atPlanck β h) c
  have hi : Continuous (fun z : Reading a × Reading a => R.live h β z.1 x) := by
    have ht := (A.U_continuous κ s).comp
      (show Continuous (fun z : Reading a × Reading a => s + z.1.val) by fun_prop)
    exact ht.clm_apply continuous_const
  have hj : Continuous (fun z : Reading a × Reading a => move ρ w h β z.1 z.2) := by
    have ht := (A.U_joint κ).comp
      (show Continuous (fun z : Reading a × Reading a => (s+z.1.val,s+z.2.val)) by fun_prop)
    exact ht
  unfold sample
  apply continuous_finset_sum
  intro o _
  by_cases ho : (L.display o.1.1,L.display o.2.1) ∈ B ∧ (o.1.2,o.2.2) ∈ S
  · simp only [if_pos ho,born,process,ContinuousLinearMap.mul_apply]
    exact ((stage R n q d y h v o.2).continuous.comp
      (hj.clm_apply ((stage R n q d y h l o.1).continuous.comp hi))).norm.pow 2
  simp only [if_neg ho]
  exact continuous_const

def footprint (B : Set (ℝ × ℝ)) : Set (Reading a × Reading a) :=
  (fun z : Reading a × Reading a => (z.1.val,z.2.val)) ⁻¹' B

theorem reading_open (a : ℝ) : OpensMeasurableSpace (Reading a × Reading a) := by
  letI : SecondCountableTopology (Reading a) :=
    (Topology.IsInducing.subtypeVal (t:={r : ℝ | |r| ≤ a})).secondCountableTopology
  exact Prod.opensMeasurableSpace

attribute [local instance] reading_open

theorem footprint_meas {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    MeasurableSet (footprint (a:=a) B) :=
  (show Continuous (fun z : Reading a × Reading a => (z.1.val,z.2.val)) by fun_prop).measurable hb

theorem Ready.sample_limit (H : Ready R N q d y C K)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (hl : |l| ≤ C) (hv : |v| ≤ C)
    {B : Set (ℝ × ℝ)} (S : Set (Fin 2 × Fin 2))
    {z : Reading a × Reading a} (hf : (z.1.val,z.2.val) ∉ frontier B) :
    Tendsto (fun h => sample R (N h) q d y h β z.1 z.2 l v x B S) (𝓝[>] 0)
      (𝓝 ((footprint B).indicator
        (fun z : Reading a × Reading a => flags q d y s c z.1 z.2 l v x S) z)) := by
  have ht := (displays_limit R (r:=z.1) (t:=z.2) hf).mul_const
    (flags q d y s c z.1 z.2 l v x S)
  have hb : Tendsto (fun h => sample R (N h) q d y h β z.1 z.2 l v x B S -
        displays R h B z.1 z.2 * flags q d y s c z.1 z.2 l v x S) (𝓝[>] 0) (𝓝 0) := by
    refine _root_.Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [H.near,R.loss_small.eventually (gt_mem_nhds (show 0 < ε/6 by positivity))]
      with h hn he
    rw [Real.dist_eq,sub_zero]
    exact (hn.event H.reach hm hx hx₁ z.1 z.2 hl hv B S).trans_lt (by linarith)
  have he := hb.add ht
  simp only [sub_add_cancel,zero_add] at he
  by_cases hz : (z.1.val,z.2.val) ∈ B
  · rw [Set.indicator_of_mem (show z ∈ footprint B from hz)]
    simpa only [if_pos hz,one_mul] using he
  rw [Set.indicator_of_notMem (show z ∉ footprint B from hz)]
  simpa only [if_neg hz,zero_mul] using he

#print axioms sample_continuous
#print axioms reading_open
#print axioms footprint_meas
#print axioms Ready.sample_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
