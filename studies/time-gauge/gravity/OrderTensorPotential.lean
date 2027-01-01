import ScalarIdeal
import ShapePowerTrace
import OrderFamilyWords

/-! # The scalar-free part of the proper-lapse potential -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

def geomR (N : R) : L := region.constant N * Conformal.curvature
def gradient (N : R) : L := HJ.U N + geomR N
def power (N : R) (j : ℕ) : L := smearedVolume N * scalar^j

theorem read_gradient (N : R) (z : Q) :
    region.read z (gradient N) = region.read z (gradTerm (N * sigma z)) := by
  have k := congrArg (region.read z) (spatial_split (N * sigma z))
  rw [Half.subleading,curve,map_add,Retarded.read_neg,map_mul,map_mul,read_frozen] at k
  rw [gradient,geomR,map_add,map_mul,Region.read_const]
  change region.read z (region.constant N * energyDensity (Interaction.const 0) 0) + _ = _
  rw [map_mul,Region.read_const,k]
  abel

theorem gradient_weight (N : R) : ShiftsScalar 2 (mult (gradient N)) := by
  apply ShiftsScalar.homogeneous
  intro s z
  have h : region.read (rescalar s z) (gradient N) =
      Real.exp (((2:ℤ):ℝ)*s) • region.read z (gradient N) := by
    rw [read_gradient,read_gradient,rescalar,fixed_sigma,fixed_gradient,←Real.exp_nat_mul]
    norm_num
  exact (congrArg avg h).trans (map_smul avg _ _)

theorem spatial_R (N : R) : ShiftsScalar 0 (mult (geomR N)) := by
  apply ShiftsScalar.metric
  intro z p
  have hg : g (fixed z p) = g z := rfl
  apply congrArg avg
  simp only [geomR,map_mul,Region.read_const,Conformal.curvature_read,hg]

theorem power_weight (N : R) (j : ℕ) : ShiftsScalar (j:ℤ) (mult (power N j)) := by
  apply ShiftsScalar.homogeneous
  intro s z
  have hg : g (rescalar s z) = g z := rfl
  have k : region.read (rescalar s z) (power N j) =
      Real.exp (((j:ℤ):ℝ)*s) • region.read z (power N j) := by
    simp only [power,smearedVolume,map_mul,map_pow,Region.read_const,read_v,hg,read_scalar,rescalar_phi]
    apply eval_ext
    intro x
    simp only [map_mul,map_pow,map_smul,smul_eq_mul,mul_pow]
    rw [←Real.exp_nat_mul,Int.cast_natCast]
    ring
  exact (congrArg avg k).trans (map_smul avg _ _)

theorem volume_weight (N : R) : ShiftsScalar 0 (mult (smearedVolume N)) := by
  simpa only [power,pow_zero,mul_one,Nat.cast_zero] using power_weight N 0

theorem interaction (B : Theory) (N : R) :
    (normal B.u B.Λ N).U = (normal (Interaction.const 0) B.Λ N).U +
      ((B.κ/2) • power N 2 + (B.b/6) • power N 3 + (B.d/24) • power N 4) := by
  rw [HJ.potential_split B.Λ N,Weight.potential_eq B.u B.Λ N]
  have e := B.model
  unfold Model at e
  simp only [Interaction.plus,e,potential_eq,Interaction.const,constR,Algebra.smul_def,power]
  ring

#print axioms gradient_weight
#print axioms spatial_R
#print axioms power_weight
#print axioms interaction

end TensorSeries
end Order

end ADM.Quantum.Response
