import TorusComplementLaplace

/-! # A smooth inverse on the nonconstant tensor harmonics -/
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

open LatticeTT (freq_sq freqSq_pos pol_norm)
open Project (forward_moment total_expansion moment)

def source (f : R) (a b : I) : Tensor R :=
  fun i j => if i = a then (if j = b then f else 0) else 0

theorem source_read (f : R) (a b : I) (p : Ray) (l t : Fin 2) :
    readout (source f a b) (p,l,t) =
      pol p.val l a b * avg (f * sine p.val (shift t)) := by
  simp only [readout,pair,source,mul_ite,mul_zero]
  simp [atomTT,tensor,map_smul,mul_comm (sine p.val (shift t))]

def lowerMode (x : Data) (i : Index) := -x i / K i^2

theorem lower_rapid {x : Data} (hx : Rapid x) : Rapid (lowerMode x) := by
  intro n
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _)) (fun i => ?_) (hx n)
  rw [lowerMode,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (K i))]
  exact mul_le_mul_of_nonneg_left
    (div_le_self (abs_nonneg _) (one_le_pow₀ (K_ge_one i))) (pow_nonneg (K_pos i).le _)

def inverseTT (A : Tensor R) := total (lower_rapid (readout_rapid A))

theorem inverse_read (A : Tensor R) (i : Index) :
    readout (inverseTT A) i = -readout A i / K i ^ 2 := by
  rw [readout,inverseTT,← field_pair,atom_pack,(total_expansion _).read]
  rfl

theorem lower_moment (A : Tensor R) (a b : I) (p : Ray) (t : Fin 2) :
    avg (lap (inverseTT A a b) * sine p.val (shift t)) =
      ∑ l : Fin 2, (readout A (p,l,t)/2) * pol p.val l a b := by
  rw [lap_test]
  have h := congrFun (congrFun
    (forward_moment (total_free (lower_rapid (readout_rapid A))) p t) a) b
  change moment (inverseTT A) (sine p.val (shift t)) a b =
    (∑ l : Fin 2, (readout (inverseTT A) (p,l,t)/2) • pol p.val l) a b at h
  simp only [moment,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inverse_read,K,freq_sq] at h
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have e := (freqSq_pos (forward_ne p.property)).ne'
  field_simp

#print axioms source_read
#print axioms lower_moment
end ADM.Quantum.TorusAtlas.Complementary
