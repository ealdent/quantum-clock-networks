import LatticeAtlasDecode
import Mathlib.Analysis.Analytic.OfScalars

/-! # Lifting scalar power series to the supremum-norm space
A scalar analytic function around a constant sequence has the same expansion,
with powers taken in the Banach algebra of bounded real sequences. -/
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

open scoped NNReal ENNReal
open FormalMultilinearSeries

abbrev uniform (a : ℝ) : Sequence := BoundedContinuousFunction.const Index a

theorem coordinate_analytic {f : ℝ → ℝ} {F : Sequence → Sequence}
    (ev : ∀ x i, F x i = f (x i)) {a : ℝ} (ha : AnalyticAt ℝ f a) :
    AnalyticAt ℝ F (uniform a) := by
  letI : Nonempty Index := ⟨idx (HJ.Flow.DeSitter.Torus.catalog 0) 0⟩
  obtain ⟨p,r,hp⟩ := ha
  let q := ofScalars Sequence p.coeff
  obtain ⟨b,hb,hbr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hq : (b : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable
    have h := p.summable_norm_mul_pow (hbr.trans_le hp.r_le)
    simpa only [q,ofScalars_norm,norm_apply_eq_norm_coef] using h
  refine ⟨q,b,hq,hb,?_⟩
  intro y hy
  have ht := (q.summable (EMetric.ball_subset_ball hq hy)).hasSum
  have he (i : Index) : y i ∈ EMetric.ball (0:ℝ) r := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (y.norm_coe_le_norm i)) (hy.trans hbr)
  have eq : (∑' n, q n (fun _ => y)) = F (uniform a + y) := by
    ext i
    let l : Sequence →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ i
    have u := l.hasSum ht
    apply u.unique
    rw [ev]
    change HasSum _ (f (a + y i))
    refine (hp.hasSum (he i)).congr_fun ?_
    intro n
    change (ofScalars Sequence p.coeff n (fun _ => y)) i = _
    rw [ofScalars_apply_eq,BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.pow_apply,apply_eq_pow_smul_coeff,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [← eq]
  exact ht

#print axioms coordinate_analytic
end ADM.Quantum.LatticeAtlas
