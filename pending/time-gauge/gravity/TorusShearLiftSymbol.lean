import EraseBracket
import NormalWaveShift

/-! # The metric, inverse metric and densitized inverse at arbitrary smooth smearings -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

/-- The external field is fixed under configuration variations. -/
def fixed (A : Tensor R) : Tensor L := fun i j => region.constant (A i j)

def position (A : Tensor R) : L := pair (fixed A) metric.q
def inverse (A : Tensor R) : L := pair (fixed A) metric.b
def density (A : Tensor R) : L := metric.v * inverse A

theorem position_read (z : Q) (A : Tensor R) :
    region.read z (position A) = pair A (g z).q := by
  simp only [position,fixed,pair,map_sum,map_mul,Region.read_const,read_q]

theorem inverse_read (z : Q) (A : Tensor R) :
    region.read z (inverse A) = pair A (g z).b := by
  simp only [inverse,fixed,pair,map_sum,map_mul,Region.read_const,read_b]

theorem position_vel (z : Q) (A : Tensor R) (v : Fields J) :
    region.velocity z (position A) v = pair A (unpack (project region.flip v)).1 := by
  simp only [position,fixed,pair,velocity_sum,Region.velocity_mul,Region.velocity_const,
    Region.read_const,velocity_q,zero_mul,zero_add]

theorem inverse_vel (z : Q) (A : Tensor R) (v : Fields J) :
    region.velocity z (inverse A) v =
      -pair A (both (g z).b (unpack (project region.flip v)).1) := by
  simp only [inverse,fixed,pair,velocity_sum,Region.velocity_mul,Region.velocity_const,
    Region.read_const,Forced.inverse_velocity,zero_mul,zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => mul_neg _ _

theorem inverse_mom (z : Q) (hA : ADM.Sym A) :
    region.mom z (inverse A) = pack (-(both (g z).b A), (0:R)) := by
  apply mom_of_symmetric
  · intro i j
    simp only [Pi.neg_apply,both_sym _ hA i j]
  intro v hv
  rw [inverse_vel,project_pack _ hv,unpack_pack,Symbol.test,Symbol.contract,zero_mul,
    add_zero,pair_both _ _ _ (g z).sb,pair_comm v.1]
  change avg _ = avg (pair (-(both (g z).b A)) v.1)
  rw [← neg_one_smul R (both _ _),scale_pair]
  apply congrArg avg
  ring

theorem inverse_step (z : Q) (hA : ADM.Sym A) :
    step (inverse A) z =
      pack ((g z).w • ((half R * pair A (g z).b) • (g z).q - A), 0) := by
  have e : pair (g z).q (both (g z).b A) = pair A (g z).b := by
    rw [pair_both _ _ _ (g z).sb,both_act,sym_transpose (g z).sb,
      ← act_assoc,(g z).inverse,delta_act]
  rw [step,kernel_A,inverse_mom z hA,unpack_pack,Symbol.A_eq,Symbol.K,
    ← neg_one_smul R (both (g z).b A),both_mul,pair_mul,e,both_cancel _ _ (g z).reverse,
    one_mul]
  apply congrArg pack
  apply Prod.ext
  · funext i j
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  · exact mul_zero _

#print axioms inverse_mom
#print axioms inverse_step

end ADM.Quantum.ShearLift
