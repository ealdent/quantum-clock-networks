import InvariantEnergy
import ADMLocalTransport
import GraphCriterion

/-! # Exact spatial constraints for the two integrated factors -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 195000

variable (a : Interaction) (X : Vec R) (u : Interaction) (Λ : ℝ)

theorem scalar_transport : Transport X a.val 0 := by
  intro z
  rw [map_zero,zero_add,a.field,velocity_scalar,tangent_X,
    project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
  change chart.dir X (region.read z a.val) =
    region.read z a.slope * chart.dir X (phi z)
  have he (i : I) : chart.d i (region.read z a.val) =
      region.read z a.slope * chart.d i (phi z) := by
    simpa only [Region.read_space,read_scalar,map_mul] using congrArg (region.read z) (a.spatial i)
  simp only [Electric.Chart.dir,he,Finset.mul_sum,mul_left_comm (region.read z a.slope)]

theorem energy_shift (z : Q) :
    region.calculus.value z ((tangent X).S (a.val * energyDensity u Λ)) = 0 := by
  rw [(tangent X).value]
  have h := Transport.potential u Λ z (scalar_transport a X)
  change pairing _ _ = -region.calculus.value z ((0:L) * energyDensity u Λ) at h
  rw [zero_mul,HJ.value_zero,neg_zero] at h
  exact h

theorem volume_shift (z : Q) :
    region.calculus.value z ((tangent X).S (metric.v * a.val)) = 0 := by
  have ha := scalar_transport a X z
  rw [map_zero,zero_add] at ha
  have h := volume_flow z (region.read z a.val) X
  rw [← tangent_X,volume_value,← region.euler,smearedVolume,Region.velocity_mul,
    Region.velocity_const,zero_mul,zero_add,Region.read_const,ha] at h
  rw [(tangent X).value]
  change pairing (region.mom z (metric.v * a.val)) ((tangent X).X z) = 0
  rw [← region.euler,Region.velocity_mul,map_add,read_v,mul_comm _ (region.read z a.val),
    mul_comm (g z).v,h,neg_add_cancel]

theorem mul_preserves {b : L} (h : ∀ X z, region.calculus.value z ((tangent X).S b) = 0)
    {p : Wave} (hp : p ∈ spatialKernel) : mult b p ∈ spatialKernel := by
  apply mem_spatialKernel.mpr
  intro Y
  have e := LinearMap.congr_fun (D_mul Y b) p
  rw [br_apply,mem_spatialKernel.mp hp Y,map_zero,sub_zero,LinearMap.smul_apply] at e
  rw [e]
  apply Subtype.ext
  funext z
  change (-Complex.I) * (mult ((tangent Y).S b) p).val z = 0
  rw [mult_apply,h Y z,Complex.ofReal_zero,zero_mul,mul_zero]

theorem weighted_preserves {p : Wave} (hp : p ∈ spatialKernel) :
    mult (a.val * energyDensity u Λ) (mult (metric.v * a.val) p) ∈ spatialKernel :=
  mul_preserves (fun Y z => energy_shift a Y u Λ z) (mul_preserves (volume_shift a) hp)

theorem weighted_spatial : weightedWave u Λ a.val ∈ spatialKernel := by
  rw [weightedWave,← mult_seed]
  exact weighted_preserves a u Λ (mem_spatialKernel.mpr D_seed)

#print axioms scalar_transport
#print axioms energy_shift
#print axioms volume_shift
#print axioms mul_preserves
#print axioms weighted_preserves
#print axioms weighted_spatial
end ADM.Quantum.Invariant
