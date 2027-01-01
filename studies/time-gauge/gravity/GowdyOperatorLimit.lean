import GowdyOperatorMean
import GowdyOperatorCCR

/-!
# Sharp spectral cutoffs and the normalized physical observable
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

/-- The true one-oscillator endomorphisms give exactly the local operator
used in the paired product. -/
theorem site_ordered (F : Form) (c : ℝ) (z : Label) :
    siteEnergy F c z =
      ket₂ (ordered F Qop Pop (reading (.atom z.q z.p))).val (W z.r z.s Weyl.vacuum) +
      ket₂ (W z.q z.p Weyl.vacuum) (ordered F Qop Pop (reading (.atom z.r z.s))).val -
      (2 * (c:ℂ)) • coherent z := by
  rw [ordered_read,ordered_read]
  rfl

namespace Prescription

variable (A : Prescription)

theorem physical_sum (x : test) :
    HasSum (fun i => (atSite i (A.F i) (A.c i)).evaluate x) (A.evaluate x) := by
  refine test_induction (P := fun y =>
    HasSum (fun i => (atSite i (A.F i) (A.c i)).evaluate y) (A.evaluate y)) x ?_ ?_ ?_ ?_
  · intro w
    simp only [evaluate_packet,atSite_act]
    exact (A.term_sum w).hasSum.mapL avgMap
  · simp only [map_zero,hasSum_zero]
  · intro u v hu hv
    simp only [map_add]
    exact hu.add hv
  · intro c u hu
    simp only [map_smul]
    exact hu.const_smul c

theorem vacuum_evaluate : A.evaluate ⟨Physical.vacuum,test_vacuum⟩ = A.onVacuum :=
  A.vacuum_action

end Prescription

def truncChange (s a t : ℝ) (N : ℕ) : test →ₗ[ℂ] fixed :=
  period⁻¹ • (∑ i ∈ range N, (atSite i (integrated (freq i) s a t)
    (integratedCounter (freq i) a t)).evaluate)

def truncRate (s t : ℝ) (N : ℕ) : test →ₗ[ℂ] fixed := period⁻¹ • truncate s t N

variable {s a t : ℝ}

theorem truncChange_limit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    Tendsto (fun n => truncChange s a t n x) atTop (𝓝 (gammaChange s a t x)) := by
  simp only [truncChange,LinearMap.smul_apply,LinearMap.sum_apply,gammaChange,motion_eq hs ha ht]
  exact tendsto_const_nhds.smul ((accumulated hs ha ht).physical_sum x).tendsto_sum_nat

theorem truncRate_limit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    Tendsto (fun n => ⟪x.val,truncRate s t n y⟫_ℂ) atTop (𝓝 (gammaRate s a t x y)) := by
  simp only [truncRate,LinearMap.smul_apply,inner_smul_right,gammaRate]
  exact (truncate_matrix_limit hs ha ht x y).const_mul _

theorem atSite_vacuum (F : Form) (c : ℝ) (i : ℕ) :
    (atSite i F c).evaluate ⟨Physical.vacuum,test_vacuum⟩ = vacuumTerm F c i := by
  rw [Prescription.vacuum_evaluate]
  apply Subtype.ext
  change (atSite i F c).act rest = (vacuumTerm F c i).val
  rw [vacuumTerm_val,atSite_act]

def totalCounter (t : ℝ) (N : ℕ) := ∑ i ∈ range N, 2 * (counter (freq i) t:ℂ)

theorem truncRate_vacuum (s t : ℝ) (N : ℕ) :
    truncRate s t N ⟨Physical.vacuum,test_vacuum⟩ =
      period⁻¹ • instant s t N (totalCounter t N) := by
  rw [truncRate,LinearMap.smul_apply,truncate_apply,instant,totalCounter,sum_smul,←sum_sub_distrib]
  apply congrArg (fun x => period⁻¹ • x)
  refine sum_congr rfl fun i _ => ?_
  rw [oscillator,atSite_vacuum,vacuumTerm,vacuumTerm,sub_zero,Complex.ofReal_sub]
  module

def centeredCut (s t : ℝ) (N : ℕ) : fixed :=
  let w := truncRate s t N ⟨Physical.vacuum,test_vacuum⟩
  w - ⟪Physical.vacuum,w⟫_ℂ • Physical.vacuum

theorem centeredCut_variance (s t : ℝ) (N : ℕ) :
    ‖centeredCut s t N‖^2 = vacuumVariance s t N / Back.period^2 := by
  have h (c : ℂ) : instant s t N c - ⟪Physical.vacuum,instant s t N c⟫_ℂ • Physical.vacuum =
      ∑ i ∈ range N, (2 * (raw (freq i) s t).pair) • physicalPair i := by
    rw [sub_eq_iff_eq_add,add_comm]
    exact instant_decompose s t N c
  have hp := physicalPair_orthonormal.orthogonalFamily.norm_sum
    (fun i => 2 * (raw (freq i) s t).pair) (range N)
  simp only [LinearIsometry.toSpanSingleton_apply] at hp
  unfold centeredCut
  dsimp only
  rw [truncRate_vacuum,inner_smul_right,mul_smul,← smul_sub,h,norm_smul,mul_pow,
    hp,norm_inv,period_norm,vacuumVariance]
  ring

theorem centeredCut_rate (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => ‖centeredCut s t n‖^2 / n) atTop (𝓝 (1/(16 * Real.pi^2 * t^2))) := by
  simp only [centeredCut_variance]
  exact gamma_variance_rate hs ht

theorem truncRate_diverges (hs : 0 < s) (ht : 0 < t) {x : test} (hx : ‖x.val‖ = 1)
    (c : ℕ → ℂ) :
    Tendsto (fun n => ‖truncRate s t n x - c n • x.val‖) atTop atTop := by
  have h := cutoff_norm_diverges hs ht hx (fun n => period * c n)
  have hp : 0 < ‖period⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero period_ne)
  refine (h.const_mul_atTop hp).congr' (Eventually.of_forall fun n => ?_)
  simp only [truncRate,LinearMap.smul_apply,←norm_smul,smul_sub,smul_smul,
    inv_mul_cancel_left₀ period_ne]

#print axioms site_ordered
#print axioms Prescription.physical_sum
#print axioms truncChange_limit
#print axioms truncRate_limit
#print axioms atSite_vacuum
#print axioms truncRate_vacuum
#print axioms centeredCut_variance
#print axioms centeredCut_rate
#print axioms truncRate_diverges
end ADM.Gowdy.Operator
