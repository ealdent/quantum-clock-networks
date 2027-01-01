import LatticeAtlasOverlap
import LatticeAtlasCanonical

/-! # Neutral vacuum data with every nonzero Fourier TT channel active -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

variable (u : Atlas s c)

def Atlas.tail : State := (s,uniform (u.t/2),uniform (u.t/2))

theorem Atlas.tail_inside : Ball s u.t u.tail := by
  have e : ‖uniform (u.t/2)‖ < u.t := by
    refine (BoundedContinuousFunction.norm_const_le _).trans_lt ?_
    rw [Real.norm_eq_abs,abs_of_pos (half_pos u.radius)]
    exact half_lt_self u.radius
  exact ⟨u.radius,by simpa [Atlas.tail] using u.radius,e,e⟩

theorem Atlas.tail_vacuum : LatticeExact.Vacuum c (u.z u.tail) (u.W u.tail) :=
  u.diagonal u.tail_inside

theorem Atlas.q_amplitude (h : Ball s u.t d) (i : Index) :
    pairing (TensorForm.vector i) (packT (u.q d)) =
      Real.exp (2*d.1) * coefficient d.2.1 i := by
  have e : pairing (TensorForm.vector i) (packT delta) = 0 := by
    rw [← atom_pack,field_pair,pair_comm,(atom_free i).trace,map_zero]
  rw [u.physical_metric,map_smul,map_add,map_smul,map_add,e,zero_add,smul_eq_mul,
    (u.expansionX h).read i]

theorem Atlas.tail_active (i : Index) :
    0 < pairing (TensorForm.vector i) (packT (u.q u.tail)) ∧
    0 < pairing (TensorForm.vector i) (packT (u.P u.tail)) := by
  rw [u.q_amplitude u.tail_inside,u.readP u.tail_inside]
  have h : 0 < envelope i * (u.t/2) := mul_pos (envelope_pos i) (half_pos u.radius)
  exact ⟨mul_pos (Real.exp_pos _) h,mul_pos (Real.exp_pos _) h⟩

theorem Atlas.tail_infinite :
    (Function.support (fun i => pairing (TensorForm.vector i) (packT (u.q u.tail)))).Infinite := by
  have he : Function.support (fun i => pairing (TensorForm.vector i) (packT (u.q u.tail))) =
      Set.univ := Set.eq_univ_of_forall fun i => (u.tail_active i).1.ne'
  rw [he]
  letI : Infinite Index := Infinite.of_injective (HJ.Flow.DeSitter.Torus.indices.symm)
    HJ.Flow.DeSitter.Torus.indices.symm.injective
  exact Set.infinite_univ

theorem infinite_vacuum (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ (z : Q) (W : ADM.State R), LatticeExact.Vacuum c z W ∧
      ∀ i, 0 < pairing (vector i) (packT (g z).q) := by
  obtain ⟨u⟩ := atlas_exists s hc
  exact ⟨u.z u.tail,u.W u.tail,u.tail_vacuum,fun i => (u.tail_active i).1⟩

#print axioms Atlas.tail_active
#print axioms Atlas.tail_infinite
#print axioms infinite_vacuum
end ADM.Quantum.LatticeAtlas
