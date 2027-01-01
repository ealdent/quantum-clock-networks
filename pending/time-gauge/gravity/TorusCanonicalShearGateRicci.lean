import TorusCanonicalShearGateMirrored

/-! # Gauge-independent signed launches read the actual Einstein metric -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

open ADM.Slice.Fiber (clipped clipped_eq)
open TorusSpace (avg avg_one)
open TorusAtlas (Gauge)
open TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact)
open TorusModuli (matrix)
variable (r : Ray u a j p T ε γ)
include r

theorem Ray.moving : Motion.Moving.Segment u a T ε γ where
  solution t ht := ⟨r.segment.solution.inside t ht, _, r.segment.solution.ode t ht,
    r.segment.solution.rate ht⟩
  smooth t ht := r.segment.solution.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)
  scale t ht := (r.segment.solution.time ht).trans (by rw [r.segment.start])
  time := r.segment.time
  interval := r.segment.interval
  margin := r.segment.margin
  small := r.segment.small

theorem Ray.einstein (b : Gauge u) (x : ADM.Slice.X) (ht : |t| ≤ T) (v w : ADM.Slice.V) :
    TorusAtlas.Spacetime.Geometry.ricci b γ t x v w = (3*c^2/16)*ADM.Slice.Einstein.ambient b γ (t,x) v w :=
  ADM.Slice.Einstein.segment_einstein b r.moving
    ((u.vacuum_iff (r.segment.solution.inside _ r.segment.solution.start)).mp
      (r.segment.solution.vacuum r.segment.solution.start)) (r.moving.in_time ht) x v w

private theorem mix_at (b : Gauge u) (x : ADM.Slice.X) (ht : |t| ≤ T)
    {A : Tensor ℝ} {B : Tensor TorusSpace.R} (hB : ∀ i k, B i k = A i k • (1:TorusSpace.R)) :
    ADM.Slice.Multi.spatialProbe A (ADM.Slice.Einstein.ambient b γ (t,x)) = avg (pair B (u.q (γ t))) := by
  have hi := abs_lt.mp (ht.trans_lt r.segment.margin)
  have hc := LatticeChart.constant_entry fun v =>
    ((r.segment.solution.pure _ hi).metric_shift (r.segment.solution.inside _ hi) v).symm
  have hp : ADM.Slice.Multi.spatialProbe A (ADM.Slice.Einstein.ambient b γ (t,x)) = ADM.Slice.Signal.mix b γ T x A t := by
    simp only [ADM.Slice.Signal.mix,ADM.Slice.Fiber.covSignal,clipped_eq ht]
    rfl
  rw [hp]
  simp only [ADM.Slice.Signal.mix,ADM.Slice.Signal.spatial,clipped_eq ht,pair,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hB i k,hc i k,smul_mul_assoc,one_mul,map_smul,map_smul,map_smul,
    map_one,avg_one,smul_eq_mul,smul_eq_mul]

theorem Ray.metric (b : Gauge u) (x : ADM.Slice.X) (ht : |t| ≤ T) :
    ADM.Slice.Multi.spatialProbe ADM.Slice.Signal.third (ADM.Slice.Einstein.ambient b γ (t,x)) = Real.exp (2*(s+t)) ∧
    ADM.Slice.Branch.Tensor.ratio a j (ADM.Slice.Einstein.ambient b γ (t,x)) = pointer u a γ j t := by
  have hd (i k : I) : (ADM.delta : Tensor TorusSpace.R) i k =
      (ADM.delta : Tensor ℝ) i k • (1:TorusSpace.R) := by
    by_cases h : i = k <;> simp [ADM.delta,h]
  have hB (i k : I) : TorusModuli.basis j i k =
      matrix (Pi.single j 1) i k • (1:TorusSpace.R) := rfl
  have hm (A : Tensor ℝ) (z : ℝ) : ADM.Slice.Multi.spatialProbe (z • A) (ADM.Slice.Einstein.ambient b γ (t,x)) =
      z * ADM.Slice.Multi.spatialProbe A (ADM.Slice.Einstein.ambient b γ (t,x)) := by
    simp only [ADM.Slice.Multi.spatialProbe,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [ADM.Slice.Branch.Tensor.ratio,ADM.Slice.Signal.third,ADM.Slice.Signal.weight,hm,hm,mix_at r b x ht hd,mix_at r b x ht hB,
    ← div_eq_inv_mul,← scaleSquared]
  constructor
  · rw [scale_exact (r.segment.solution.inside _ (abs_lt.mp (ht.trans_lt r.segment.margin))),
      r.segment.scale ht]
  · rw [pointer,TorusAtlas.Homogeneous.signal,TorusAtlas.Homogeneous.reading,mul_div_assoc]

#print axioms Ray.metric
#print axioms Ray.einstein
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
