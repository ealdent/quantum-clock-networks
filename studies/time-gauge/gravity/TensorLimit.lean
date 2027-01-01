import TensorBounds
import VolumeAll
import HJClock

/-! # Large-action limit for the normalized tensor Gaussian in the physical measurement -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG KG.Observe MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1040000

variable {c k V T M : ℝ} {d : ℂ}

theorem tensor_mem (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (V : ℝ) :
    MemLp (slice (tensor c k d) V) 2 (volume : Measure ℝ) :=
  (Flow.born c k d hc hk hd (time c V)).1

def input (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) : H :=
  (tensor_mem hc hk hd 1).toLp _

theorem input_unit (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) :
    ‖input hc hk hd‖ = 1 := by
  have e : ‖input hc hk hd‖^2 = 1 := by
    rw [input,trace_norm]
    exact tensor_normalized hc hk hd 1
  nlinarith [norm_nonneg (input hc hk hd)]

theorem tensor_defines (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (hm : 0 < M) :
    Physical (speed M) (M*c) (coupling M k) (exactWave M c k (tensor c k d)) ∧
    Starts (M*c) (start (tensor c k d)) (exactWave M c k (tensor c k d)) :=
  ⟨(tensor_envelope hc hk hd 1).physical hm,(tensor_envelope hc hk hd 1).starts hm⟩

theorem tensor_readout (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im)
    (hm : 0 < M) (hV : 0 < V) {S : Set ℝ} (hS : MeasurableSet S) :
    conditional (observe (speed_pos hm).ne' (coupling_nonneg hm k) (M*c) (Real.log V))
      (input hc hk hd) hS =
    (Read.position (slice (exactWave M c k (tensor c k d)) V)).real S := by
  obtain ⟨hp,hi⟩ := tensor_defines hc hk hd hm
  exact born_classical (speed_pos hm).ne' (coupling_nonneg hm k) (mul_ne_zero hm.ne' hc)
    (tensor_envelope hc hk hd 1).start_c2 (tensor_mem hc hk hd 1)
    (show 0 < mass (start (tensor c k d)) by
      rw [show mass (start (tensor c k d)) = 1 from tensor_normalized hc hk hd 1]; exact one_pos)
    hp hi hV hS

theorem tensor_uniform (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (ht : 1 ≤ T) :
    ∃ J K : ℝ → ℝ, ∃ b : Bounds T (tensor c k d) J K,
      TendstoUniformly ((tensor_envelope hc hk hd T).corrected b (tensor_mem hc hk hd 1) hc)
        ((tensor_envelope hc hk hd T).envelope_state b (tensor_mem hc hk hd 1)) atTop := by
  obtain ⟨J,K,h⟩ := tensor_bounds hc hk hd ht
  exact ⟨J,K,h,(tensor_envelope hc hk hd T).uniform h (tensor_mem hc hk hd 1) hc⟩

theorem tensor_limit (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, C < M → ∀ V ∈ Icc 1 T,
      0 < mass (slice (exactWave M c k (tensor c k d)) V) ∧
      IsProbabilityMeasure (Read.position (slice (exactWave M c k (tensor c k d)) V)) ∧
      ∀ S : Set ℝ, MeasurableSet S →
        |(Read.position (slice (exactWave M c k (tensor c k d)) V)).real S -
          (Read.position (slice (tensor c k d) V)).real S| ≤ 4 * (C / M) := by
  obtain ⟨J,K,b⟩ := tensor_bounds hc hk hd ht
  have hc' : 0 ≤ constant c T J K := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  refine ⟨_,hc',fun M hM V hV => ?_⟩
  have hm := hc'.trans_lt hM
  obtain ⟨hpos,hs,_,he⟩ := (tensor_envelope hc hk hd T).event_bound b hm hc hV
    (tensor_normalized hc hk hd V) ((div_lt_one hm).mpr hM)
  exact ⟨hpos,hs,he⟩

theorem measurement_limit (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (ht : 1 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hm : 0 < M, C < M → ∀ V ∈ Icc 1 T,
      ∀ S : Set ℝ, ∀ hS : MeasurableSet S,
        |conditional (observe (speed_pos hm).ne' (coupling_nonneg hm k) (M*c) (Real.log V))
          (input hc hk hd) hS - (Read.position (slice (tensor c k d) V)).real S| ≤
          4 * (C / M) := by
  obtain ⟨C,hC,h⟩ := tensor_limit hc hk hd ht
  refine ⟨C,hC,fun M hm hM V hV S hS => ?_⟩
  rw [tensor_readout hc hk hd hm (lt_of_lt_of_le zero_lt_one hV.1)]
  exact (h M hM V hV).2.2 S hS

#print axioms input_unit
#print axioms tensor_defines
#print axioms tensor_readout
#print axioms tensor_uniform
#print axioms tensor_limit
#print axioms measurement_limit
end ADM.Cone.Volume.WKB
