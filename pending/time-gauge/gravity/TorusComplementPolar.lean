import TorusComplementDecomposition

/-! # Exact polarization of the projected scalar and vector constraints -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open LatticeExact (center)

def mid (P P' : Tensor R) := (1/2:ℝ) • (P+P')

theorem both_real (q P : Tensor R) (a : ℝ) :
    ADM.both q (a • P) = a • ADM.both q P := by
  funext i j
  simp only [ADM.both,Pi.smul_apply,mul_smul_comm,← Finset.smul_sum]

theorem kin_polar {q : Tensor R} (hq : Sym q) (P P' : Tensor R) :
    kin q P P - kin q P' P' = pair (P-P') (TorusMetric.normal q (mid P P')) := by
  simp only [kin,TorusMetric.normal,mid,both_real,both_add,pair_sub,pair_mul,pair_rate,
    pair_add,sub_pair,pair_comm P q,pair_comm P' q,pair_both q P P' hq]
  apply eval_ext
  intro x
  simp only [map_mul,map_add,map_sub,map_smul,smul_eq_mul,show eval x (half R) = 1/2 from rfl]
  ring

theorem scalar_polar (z : Q) (a : ℝ) (P P' : Tensor R) :
    scalarEq z a P - scalarEq z a P' =
      pair (P-P') ((g z).q - a • bend z (mid P P')) := by
  have h := kin_polar (g z).sq P P'
  rw [scalarEq,scalarEq,bend,pair_sub,pair_rate,pair_mul,← h,pair_comm (P-P'),pair_sub]
  simp only [mul_sub,smul_sub]
  abel

theorem vector_polar (z : Q) (P : Tensor R) (X : Vec R) (hm : ∀ j, avg (X j) = 0) :
    avg (pair P (lie chart X (g z).q)) =
      -2 * avg (dot X (vectorEq z P)) := by
  rw [flux_smeared,dot,dot,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vectorEq,center,mul_smul_comm,mul_sub,mul_smul_comm,mul_one,map_smul,map_sub,map_smul,hm]
  simp only [smul_eq_mul]
  ring

theorem vector_mean (z : Q) (P : Tensor R) (j : I) :
    avg (vectorEq z P j) = 0 := by
  simp [vectorEq,center,avg_one]

def errorRate (z : Q) (h : Tensor R) (a : ℝ) (P : Tensor R) := h - a • bend z P

theorem rate_eq {z : Q} {h : Tensor R} (hq : (g z).q = delta+h)
    (a : ℝ) (P : Tensor R) (f : R) (X : Vec R) :
    metricRate h (errorRate z h a P) f X =
      f • ((g z).q - a • bend z P) + lie chart X (g z).q := by
  rw [metricRate,TorusLapse.perturbation,flatGauge,errorRate,hq,TorusLapse.lie_add,
    LatticeGauge.strain,smul_sub,smul_sub,smul_add]
  abel

/-- The polarized residual is the adjoint gauge pairing at the exact midpoint. -/
theorem constraint_pair {z : Q} {h : Tensor R} (hq : (g z).q = delta+h)
    (a : ℝ) (P P' : Tensor R) (f : R) (X : Vec R) (hm : ∀ j, avg (X j) = 0) :
    avg (pair (P-P') (metricRate h (errorRate z h a (mid P P')) f X)) =
      avg (f * (scalarEq z a P - scalarEq z a P')) -
        2 * avg (dot X (vectorEq z P - vectorEq z P')) := by
  rw [rate_eq hq,pair_add,pair_mul,← scalar_polar,map_add,sub_pair,map_sub,
    vector_polar z P X hm,vector_polar z P' X hm]
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,map_sub]
  ring

#print axioms kin_polar
#print axioms scalar_polar
#print axioms vector_polar
#print axioms constraint_pair
end ADM.Quantum.TorusAtlas.Complementary
