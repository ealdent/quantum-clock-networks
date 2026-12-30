import ExpandingFourthBase

/-! # Dilation and the trace pairing for an external proper lapse -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem proper_vector (z : Q) (N : R) :
    (kernel N).A z (region.mom z metric.v) =
      (-1/8:ℝ) • region.atPoint z (Conformal.field (region.constant N)) := by
  rw [kernel_A,metric_volume_mom,unpack_pack,volume_symbol,mul_one,
    Conformal.read_field,Region.read_const]
  funext j
  rcases j with _|⟨i,k⟩
  · exact (show (-1/8:ℝ) • (0:R) = 0 by rw [smul_zero]).symm
  · simp only [pack,Pi.smul_apply,smul_eq_mul]
    apply eval_ext
    intro x
    simp only [map_mul,map_smul,map_ofNat,smul_eq_mul]
    ring

theorem proper_trace (N : R) (a : L) :
    pairAt N volume (ofLabel a) =
      (-1/8:ℝ) • ofLabel (Conformal.Z (region.constant N) a) := by
  rw [HJ.sym]
  apply Subtype.ext
  funext z
  rw [pairAt_eval,volume,momentumAt_label,momentumAt_label,normal_A]
  change pairing (region.mom z a) ((kernel N).A z (region.mom z metric.v)) =
    (-1/8:ℝ) • avg (region.read z _)
  rw [proper_vector,map_smul,← Conformal.avg_Z]

theorem principal_pair (N : R) :
    pairAt N volume (ofLabel A₀) = (-1/8:ℝ) • ofLabel (principal N) := by
  rw [proper_trace,← Conformal.action_label,Conformal.action_curvature]
  rfl

theorem principal_weight : scaleAt (ofLabel A₀) = (1/2:ℝ) • ofLabel A₀ := by
  have e := principal_pair 1
  rw [trace_pair,principal,map_one,one_mul] at e
  calc
    _ = (-4:ℝ) • ((-1/4:ℝ) • scaleAt (ofLabel A₀)) := by module
    _ = _ := by rw [e]; module

theorem square_weight (N : R) :
    scaleAt (pairAt N (ofLabel A₀) (ofLabel A₀)) =
      (-1/2:ℝ) • pairAt N (ofLabel A₀) (ofLabel A₀) := by
  rw [HJ.scale_pair,principal_weight,map_smul,LinearMap.smul_apply,map_smul]
  module

theorem density_weight : scaleAt (ofLabel density) = (-1/2:ℝ) • ofLabel density := by
  rw [density,← pairAt_label,square_weight]

#print axioms proper_trace
#print axioms principal_pair
#print axioms principal_weight
#print axioms square_weight
#print axioms density_weight
end ADM.Quantum.Response.Fourth
