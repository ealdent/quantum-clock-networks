import TorusComplementPolar

/-! # Quantitative smooth uniqueness for the constraint complement

Measure the scalar residual in L² and the centered shift residual in the
homogeneous H⁻¹ norm defined by the inverse of the negative flat Laplacian.
This uses no a priori bounds on derivatives of the candidate momenta. -/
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

open TorusLapse (JX energy density flat_estimate residual_sq)
open LatticeGauge (normSq square)
variable {z : Q} {h P P' : Tensor R} {a n : ℝ}

def potential (V : Vec R) : Vec R := fun j => poisson (V j)

def residualNormSq (S : R) (V : Vec R) : ℝ :=
  avg (S^2) + 4*avg (pair (JX (potential V)) (JX (potential V)))

theorem weak_poisson (X V : Vec R) (hm : ∀ j, avg (V j) = 0) :
    avg (dot X V) = -avg (pair (JX X) (JX (potential V))) := by
  have h (j : I) : V j = lap (potential V j) := (lap_solve (hm j)).symm
  simp only [dot,pair,JX,jac,map_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => -avg (chart.d i (X j) * chart.d i (potential V j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [h j]
  simp only [lap_apply,Finset.mul_sum,map_sum,parts]

theorem scalar_sq (b : ℝ) (f S : R) :
    0 ≤ avg (S^2) + b^2 * avg (f^2) - 2*b * avg (f*S) := by
  have e := square (S - b • f)
  have t : (S - b • f)^2 = S^2 + b^2 • (f^2) - (2*b:ℝ) • (f*S) := by
    apply eval_ext
    intro x
    simp only [map_sub,map_add,map_mul,map_smul,map_pow,smul_eq_mul]
    ring
  rw [t,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  exact e

theorem residual_bound (b : ℝ) (f S : R) (X V : Vec R) (hm : ∀ j, avg (V j) = 0) :
    2*b * (avg (f*S) - 2 * avg (dot X V)) ≤
      residualNormSq S V + b^2 * energy f X := by
  rw [weak_poisson X V hm,residualNormSq,energy,density,map_add]
  linarith only [scalar_sq b f S,residual_sq (JX X) (JX (potential V)) (b/2)]

/-- Coercivity of the nonlinear projected constraint map on a fixed TT fiber.
Only the midpoint normal coefficient and the metric perturbation are bounded. -/
theorem stability (hq : (g z).q = delta+h) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (hb : ∀ x, Cap x h n) (hz : ∀ x, Cap x (errorRate z h a (mid P P')) n)
    (ha : Complement (P-P')) :
    (1 - 297*n)^2 * avg (pair (P-P') (P-P')) ≤
      residualNormSq (scalarEq z a P - scalarEq z a P') (vectorEq z P - vectorEq z P') := by
  obtain ⟨f,X,hm,he,hl⟩ := dual_bound ha hh hn hb hz
  rw [constraint_pair hq a P P' f X hm] at hl
  have hr := residual_bound (1-297*n) f (scalarEq z a P - scalarEq z a P') X
    (vectorEq z P - vectorEq z P') (by intro j; rw [Pi.sub_apply,map_sub,vector_mean,vector_mean,sub_zero])
  have hf := flat_estimate f X
  rw [← he] at hf
  linarith only [hr,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hf (sq_nonneg (1-297*n))]

theorem smooth_unique (hq : (g z).q = delta+h) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (hb : ∀ x, Cap x h n) (hz : ∀ x, Cap x (errorRate z h a (mid P P')) n)
    (ha : Complement (P-P')) (he : scalarEq z a P = scalarEq z a P')
    (hv : ∀ j, vectorEq z P j = vectorEq z P' j) : P = P' := by
  apply sub_eq_zero.mp
  refine weak_zero ha hh hn hs hb hz ?_
  intro f X hm
  rw [constraint_pair hq a P P' f X hm,he,funext hv,sub_self,sub_self]
  simp [dot]

#print axioms weak_poisson
#print axioms residual_bound
#print axioms stability
#print axioms smooth_unique
end ADM.Quantum.TorusAtlas.Complementary
