import TorusShearLiftSymbol
import ConformalExtract

/-! # The derivative of the raised inverse and volume fields -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

def prescribed (A : Tensor R) (j : J) := region.constant (pack (A,0) j)

theorem fixed_at (z : Q) (A : Tensor R) :
    region.atPoint z (prescribed A) = pack (A,0) :=
  funext fun j => region.read_const z (pack (A,0) j)

theorem inverse_local (A : Tensor R) : Ultralocal (inverse A) := by
  intro z a v
  have d : project region.flip (Contact.fieldMult J a v) =
      Contact.fieldMult J a (project region.flip v) := by
    funext j
    change (2:ℝ)⁻¹ • (a * v j + a * v (region.flip j)) =
      a * ((2:ℝ)⁻¹ • (v j + v (region.flip j)))
    rw [← mul_add,mul_smul_comm]
  have e (u : Fields J) : (unpack (Contact.fieldMult J a u)).1 = a • (unpack u).1 := rfl
  rw [inverse_vel,inverse_vel,d,e,both_mul,pair_mul]
  ring

theorem X_inverse (hA : ADM.Sym A) (j : J) :
    X (inverse A) j = metric.w * (half L * inverse A * base j - prescribed A j) := by
  apply region.extForm
  intro z
  have sub (a b : L) : region.read z (a-b) = region.read z a - region.read z b :=
    map_sub (region.read z) _ _
  rw [read_X,inverse_step z hA,map_mul,sub,map_mul,map_mul,inverse_read,read_w,
    show region.read z (half L) = half R from (region.read z).commutes _]
  rcases j with _ | ⟨i,k⟩
  · simp [base,pack,prescribed]
  · simp only [base,pack,prescribed,read_q,Region.read_const,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul]

theorem X_density (hA : ADM.Sym A) (j : J) :
    X (density A) j = constR L (1/4) * inverse A * base j - prescribed A j := by
  rw [density,Erase.X_mul Half.volume_density.ultra (inverse_local A),X_inverse hA,
    Erase.X_volume,← mul_assoc,metric.volume,one_mul]
  have c : half L + constR L (-1/4) = constR L (1/4) := by
    rw [half,constR,constR,← map_add]
    norm_num
  rw [← c]
  ring

theorem inverse_volume (z : Q) (hA : ADM.Sym A) :
    region.velocity z metric.v (step (inverse A) z) = (1/4:ℝ) • pair A (g z).b := by
  have hs : ADM.Sym ((g z).w • ((half R * pair A (g z).b) • (g z).q - A)) := by
    intro i j
    simp only [Pi.smul_apply,Pi.sub_apply,hA i j,(g z).sq i j]
  rw [velocity_v,inverse_step z hA,project_pack _ hs,unpack_pack,Metric.dv,
    pair_both _ _ _ (g z).sb,both_act,sym_transpose (g z).sb,← act_assoc,
    (g z).inverse,delta_act,scale_pair,sub_pair,scale_pair,(g z).trace_dim]
  apply eval_ext
  intro x
  have h := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at h
  simp only [map_mul,map_ofNat,map_sub,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1 / 2 from rfl]
  linear_combination (eval x (pair A (g z).b)/4)*h

open Conformal

private theorem zero_fixed (f : L) (u : R) : Z f (region.constant u) = 0 := by
  apply region.extForm
  intro z
  rw [read_Z,Region.velocity_const,map_zero]

theorem inv_weight (f : L) (A : Tensor R) :
    Z f (inverse A) = -(2*f*inverse A) := by
  simp only [inverse,pair,fixed,map_sum,Z_mul,zero_fixed,Z_b,zero_mul,zero_add,Finset.mul_sum]
  have sn (g : I → L) : -(∑ i, g i) = ∑ i, -(g i) := by
    rw [← neg_one_smul ℝ (∑ i, g i),Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => neg_one_smul ℝ _
  rw [sn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sn]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem X_weight (f : L) (hA : ADM.Sym A) (j : J) :
    Z f (X (inverse A) j) = -(3*f*X (inverse A) j) := by
  rw [X_inverse hA,Z_mul,Erase.Z_inverse,Z_sub,Z_mul,Z_mul,
    show Z f (half L) = 0 from Z_const _ _,inv_weight,Erase.Z_base,prescribed,zero_fixed]
  ring

#print axioms X_inverse
#print axioms X_density
#print axioms inverse_volume
#print axioms X_weight

end ADM.Quantum.ShearLift
