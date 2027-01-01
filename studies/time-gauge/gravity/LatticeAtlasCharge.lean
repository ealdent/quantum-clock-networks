import LatticeAtlasExpansion
import LatticeAtlasVacuum
import LatticeChargeGenerator

/-! # Unordered infinite sums for the exact residual translation obstruction -/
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

open LatticeCharge (angular partialField partial_skew partial_sine partial_cosine)

theorem group_sites {f : Index → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun i : Site => f (idx i 0) + f (idx i 1)) a := by
  have e := (Equiv.prodAssoc TensorForm.Ray (Fin 2) (Fin 2)).hasSum_iff.mpr h
  refine e.prod_fiberwise fun i => ?_
  have r := hasSum_fintype (fun b => f (idx i b))
  rw [Fin.sum_univ_two] at r
  exact r

theorem Expansion.charge_sum {x p : Data} {A B : Tensor R}
    (h : Expansion x A) (k : Expansion p B) (j : I) :
    HasSum (fun i : Site => (i.1.val j:ℝ) * angular i x p) (avg (flux A B j)) := by
  rw [flux_mean,pair_comm,← field_pair]
  refine (group_sites (k.weak (dT chart j A))).congr_fun ?_
  intro i
  rw [← partial_pack,HJ.Sample.pair_symm (partialField _ _),partial_skew,
    HJ.Sample.pair_symm (partialField _ _),partial_skew j (packT A) (vector (idx i 1)),
    partial_sine,partial_cosine,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,HJ.Sample.pair_symm (packT A),
    HJ.Sample.pair_symm (packT A),h.read,h.read]
  unfold angular
  ring

def seriesCharge (x p : Data) (j : I) :=
  ∑' i : Site, (i.1.val j:ℝ) * angular i x p

variable (u : Atlas s c)

theorem Atlas.charge_sum (h : Ball s u.t d) (j : I) :
    HasSum (fun i : Site => (i.1.val j:ℝ) * angular i (coefficient d.2.1) (coefficient d.2.2))
      (u.charge d j) := (u.expansionX h).charge_sum (u.expansionK h) j

theorem Atlas.charge_eq (h : Ball s u.t d) :
    u.charge d = seriesCharge (coefficient d.2.1) (coefficient d.2.2) :=
  funext fun j => (u.charge_sum h j).tsum_eq.symm

theorem Atlas.vacuum_series (h : Ball s u.t d) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔
      seriesCharge (coefficient d.2.1) (coefficient d.2.2) = 0 := by
  rw [u.vacuum_iff h,u.charge_eq h]

theorem Atlas.diagonal {r : ℝ} {x : Sequence} (h : Ball s u.t (r,x,x)) :
    LatticeExact.Vacuum c (u.z (r,x,x)) (u.W (r,x,x)) := by
  rw [u.vacuum_series h]
  funext j
  simp [seriesCharge,angular,mul_comm]

#print axioms Atlas.charge_sum
#print axioms Atlas.vacuum_series
#print axioms Atlas.diagonal
end ADM.Quantum.LatticeAtlas
