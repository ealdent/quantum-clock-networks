import TorusAtlasDynamics
import TorusAtlasCanonical

/-! # A genuine vacuum sequence with all five shears and every standing mode -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeCharge (angular)
open LatticeAtlas (seriesCharge site atom_pack atom_free envelope_pos)
variable (u : Atlas s c)

theorem Atlas.cutoff_charge (h : Ball s u.t d) (S : Finset Site) (j : I) :
    u.charge (cutoff S d) j = ∑ i ∈ S, (i.1.val j:ℝ) *
      angular i (coefficient d.2.1.2) (coefficient d.2.2.2) := by
  rw [u.charge_eq (h.truncate S),seriesCharge]
  refine (tsum_eq_sum (s := S) ?_).trans (Finset.sum_congr rfl ?_)
  · intro i hi
    simp [cutoff_apply,angular,coefficient,keep_apply,idx,site,hi]
  · intro i hi
    simp [cutoff_apply,angular,coefficient,keep_apply,idx,site,hi]

theorem Atlas.charge_limit (h : Ball s u.t d) :
    Tendsto (fun S => u.charge (cutoff S d)) atTop (𝓝 (u.charge d)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp only [u.cutoff_charge h]
  exact u.charge_sum h j

def Atlas.tail : State :=
  (s,(fun _ => u.t/2,LatticeAtlas.uniform (u.t/2)),(fun _ => u.t/2,LatticeAtlas.uniform (u.t/2)))

theorem Atlas.tail_inside : Ball s u.t u.tail := by
  have e : ‖LatticeAtlas.uniform (u.t/2)‖ < u.t := by
    refine (BoundedContinuousFunction.norm_const_le _).trans_lt ?_
    rw [Real.norm_eq_abs,abs_of_pos (half_pos u.radius)]
    exact half_lt_self u.radius
  have a : |u.t/2| < u.t := by rw [abs_of_pos (half_pos u.radius)]; exact half_lt_self u.radius
  exact ⟨⟨u.radius,by change |Real.exp (-s)-Real.exp (-s)| < u.t; simpa using u.radius,e,e⟩,
    fun _ => a,fun _ => a⟩

theorem Atlas.tail_vacuum : LatticeExact.Vacuum c (u.z u.tail) (u.W u.tail) :=
  u.diagonal u.tail_inside

theorem Atlas.cutoff_vacuum (S : Finset Site) :
    LatticeExact.Vacuum c (u.z (cutoff S u.tail)) (u.W (cutoff S u.tail)) :=
  u.diagonal (u.tail_inside.truncate S)

theorem Atlas.q_amplitude (h : Ball s u.t d) (i : Index) :
    pairing (TensorForm.vector i) (packT (u.q d)) =
      Real.exp (2*d.1) * coefficient d.2.1.2 i := by
  have e : pairing (TensorForm.vector i) (packT delta) = 0 := by
    rw [← atom_pack,field_pair,pair_comm,(atom_free i).trace,map_zero]
  rw [u.decoded_metric h,map_smul,map_add,map_smul,map_add,e,zero_add,smul_eq_mul,frame_read]

theorem Atlas.q_hom (h : Ball s u.t d) (i : Fin 5) :
    avg (pair (TorusModuli.basis i) (u.q d)) = Real.exp (2*d.1) * d.2.1.1 i := by
  have e : pair delta (TorusModuli.basis i) = 0 :=
    (TorusModuli.uniform_probe (Pi.single i 1)).trace
  rw [u.decoded_metric h,pair_rate,map_smul,pair_add,map_add,frame_hom,pair_comm _ delta,
    e,map_zero,zero_add,smul_eq_mul]

theorem Atlas.all_modes (i : Index) :
    0 < pairing (TensorForm.vector i) (packT (u.q u.tail)) ∧
    0 < pairing (TensorForm.vector i) (packT (u.P u.tail)) := by
  rw [u.q_amplitude u.tail_inside,u.readP u.tail_inside]
  have h : 0 < envelope i * (u.t/2) := mul_pos (envelope_pos i) (half_pos u.radius)
  exact ⟨mul_pos (Real.exp_pos _) h,mul_pos (Real.exp_pos _) h⟩

theorem Atlas.all_shears (i : Fin 5) :
    0 < avg (pair (TorusModuli.basis i) (u.q u.tail)) ∧
    0 < avg (pair (TorusModuli.basis i) (u.P u.tail)) := by
  rw [u.q_hom u.tail_inside,u.readHom u.tail_inside]
  exact ⟨mul_pos (Real.exp_pos _) (half_pos u.radius),mul_pos (Real.exp_pos _) (half_pos u.radius)⟩

theorem Atlas.tail_gap (S : Finset Site) :
    u.t / 2 ≤ ‖(cutoff S u.tail).2.1.2 - u.tail.2.1.2‖ := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset S
  let x := u.tail.2.1.2
  have e := (keep S x - x).norm_coe_le_norm (idx i 0)
  rw [BoundedContinuousFunction.sub_apply,keep_apply,if_neg (show site (idx i 0) ∉ S from hi),
    zero_sub,norm_neg,Real.norm_eq_abs,
    show x (idx i 0) = u.t/2 from rfl,abs_of_pos (half_pos u.radius)] at e
  exact e

#print axioms Atlas.charge_limit
#print axioms Atlas.all_modes
#print axioms Atlas.all_shears
#print axioms Atlas.cutoff_vacuum
#print axioms Atlas.tail_gap
end ADM.Quantum.TorusAtlas
