import SliceWeylExchangeWeak

/-! # The scalar exponential acquired by adding a central constant -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {A B : Module.End ℂ D}
  {z w d : ℂ} {T T' U : E →L[ℂ] E}


/-- Only scalar series are multiplied. In particular the weak proof
uses no Fubini or graph-domain assumption on products of pulses. -/
theorem shifted (h : Series j A z T) (L : E →L[ℂ] ℂ) (y : D) (v : ℂ) :
    HasSum (fun n => coefficient z n * L (j (((A + v • 1)^n) y)))
      (Complex.exp (z*v) * L (T (j y))) := by
  have he : HasSum (coefficient (z*v)) (Complex.exp (z*v)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ (z*v)
  have ht : HasSum (fun n => coefficient z n * L (j ((A^n) y))) (L (T (j y))) := by
    simpa only [map_smul,smul_eq_mul] using L.hasSum (h y)
  have hs := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_iff.mpr ht.summable) (summable_norm_iff.mpr he.summable)
  rw [ht.tsum_eq,he.tsum_eq,mul_comm (L (T (j y)))] at hs
  refine hs.congr_fun fun n => ?_
  have hcoeff := DFunLike.congr_fun (shift A z v n) y
  rw [LinearMap.smul_apply,LinearMap.sum_apply] at hcoeff
  rw [← smul_eq_mul,← map_smul,← map_smul,hcoeff,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.smul_apply,map_smul,map_smul,smul_eq_mul]
  ring

#print axioms shifted
end ADM.Slice.Tidal.Fock.Pulse.Exchange
