import GowdyOperatorBurst

/-!
# From square-summable creation amplitudes to norm convergence
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm Product Physical Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

structure Prescription where
  F : ℕ → Form
  c : ℕ → ℝ
  scalar : Summable (fun i => |(F i).mean - c i|)
  pair : Summable (fun i => ‖(F i).pair‖^2)

def accumulated {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) : Prescription :=
  ⟨fun i => integrated (UV.freq i) s a b,fun i => integratedCounter (UV.freq i) a b,
    integrated_mean_summable hs ha hb,integrated_pair_summable hs ha hb⟩

namespace Prescription

variable (A : Prescription)

theorem scalar_sum (w : Modes) :
    Summable fun i => (2 * (((A.F i).mean - A.c i : ℝ):ℂ)) • gen w :=
  ((A.scalar.of_abs.mapL Complex.ofRealCLM).mul_left 2).smul_const _

def term (w : Modes) (i : ℕ) := localAct (A.F i) (A.c i) w i

theorem term_sum (w : Modes) : Summable (A.term w) := by
  obtain ⟨N,hN⟩ := w.property
  have hp := (burst_sum w A.pair).const_smul (2:ℂ)
  apply (summable_nat_add_iff N).mp
  apply ((summable_nat_add_iff N).mpr ((A.scalar_sum w).add hp)).congr
  intro n
  simp only [smul_smul,term,vacant_action _ _ w _ (hN _ (Nat.le_add_left N n))]

def act (w : Modes) := ∑' i, A.term w i

theorem act_limit (w : Modes) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, A.term w i) atTop (𝓝 (A.act w)) :=
  (A.term_sum w).hasSum.tendsto_sum_nat

theorem act_symmetric (w z : Modes) :
    ⟪gen w,A.act z⟫_ℂ = ⟪A.act w,gen z⟫_ℂ := by
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) (A.act_limit z)) ?_
  have h := (A.act_limit w).inner (𝕜 := ℂ) (tendsto_const_nhds (x := gen z))
  simpa only [sum_inner,inner_sum,term,local_symmetric] using h

theorem rotate_act (θ : ℕ → ℝ) (w : Modes) :
    rotate θ (A.act w) = A.act (turn θ w) := by
  change (rotate θ).toContinuousLinearEquiv.toContinuousLinearMap (∑' i, A.term w i) = _
  rw [ContinuousLinearMap.map_tsum _ (A.term_sum w)]
  exact tsum_congr fun i => rotate_local (A.F i) (A.c i) θ w i

end Prescription

#print axioms accumulated
#print axioms Prescription.term_sum
#print axioms Prescription.act_limit
#print axioms Prescription.act_symmetric
#print axioms Prescription.rotate_act
end ADM.Gowdy.Operator
