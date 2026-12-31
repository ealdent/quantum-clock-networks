import SlicePairBase
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Assembling square-summable families of bounded maps -/
noncomputable section
namespace ADM.Slice.FiberSum
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1050000

variable {ι E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Space (ι K : Type) [NormedAddCommGroup K] := lp (fun _ : ι => K) 2

variable {a b : ι → E →L[ℂ] K}

theorem summable_dist (ha : Summable fun i => ‖a i‖^2)
    (hb : Summable fun i => ‖b i‖^2) : Summable fun i => ‖a i - b i‖^2 := by
  have hm : Memℓp a 2 := memℓp_gen (by simpa using ha)
  have hn : Memℓp b 2 := memℓp_gen (by simpa using hb)
  simpa using (hm.sub hn).summable (by norm_num)

theorem image_bound (a : ι → E →L[ℂ] K) (v : E) (i : ι) :
    ‖a i v‖^2 ≤ ‖a i‖^2 * ‖v‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((a i).le_opNorm v) _

theorem image_summable (ha : Summable fun i => ‖a i‖^2) (v : E) :
    Summable fun i => ‖a i v‖^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (image_bound a v) (ha.mul_right (‖v‖^2))

def assemble (a : ι → E →L[ℂ] K) (ha : Summable fun i => ‖a i‖^2) :
    E →ₗ[ℂ] Space ι K where
  toFun v := ⟨fun i => a i v,memℓp_gen (by simpa using image_summable ha v)⟩
  map_add' v w := lp.ext (funext fun i => map_add (a i) v w)
  map_smul' z v := lp.ext (funext fun i => map_smul (a i) z v)

theorem assemble_bound (ha : Summable fun i => ‖a i‖^2) (v : E) :
    ‖assemble a ha v‖ ≤ Real.sqrt (∑' i, ‖a i‖^2) * ‖v‖ := by
  have he : ‖assemble a ha v‖^2 = ∑' i, ‖a i v‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (assemble a ha v)
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)]
  refine ((image_summable ha v).tsum_le_tsum (image_bound a v) (ha.mul_right (‖v‖^2))).trans_eq ?_
  exact (ha.hasSum.mul_right (‖v‖^2)).tsum_eq

/-- The input vector is shared across every fiber. -/
def lift (a : ι → E →L[ℂ] K) (ha : Summable fun i => ‖a i‖^2) : E →L[ℂ] Space ι K :=
  (assemble a ha).mkContinuous (Real.sqrt (∑' i, ‖a i‖^2)) (assemble_bound ha)

@[simp] theorem lift_apply (a : ι → E →L[ℂ] K) (ha : Summable fun i => ‖a i‖^2)
    (v : E) (i : ι) : lift a ha v i = a i v := rfl

theorem lift_norm_sq (ha : Summable fun i => ‖a i‖^2) :
    ‖lift a ha‖^2 ≤ ∑' i, ‖a i‖^2 := by
  refine (Real.le_sqrt (norm_nonneg (lift a ha)) (tsum_nonneg fun _ => sq_nonneg _)).mp ?_
  exact (lift a ha).opNorm_le_bound (Real.sqrt_nonneg _) (assemble_bound ha)

theorem lift_sub (ha : Summable fun i => ‖a i‖^2) (hb : Summable fun i => ‖b i‖^2) :
    lift a ha - lift b hb = lift (fun i => a i - b i) (summable_dist ha hb) :=
  ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)

theorem lift_dist (ha : Summable fun i => ‖a i‖^2) (hb : Summable fun i => ‖b i‖^2) :
    ‖lift a ha - lift b hb‖^2 ≤ ∑' i, ‖a i - b i‖^2 := by
  rw [lift_sub ha hb]
  exact lift_norm_sq (summable_dist ha hb)

#print axioms summable_dist
#print axioms lift_apply
#print axioms lift_norm_sq
#print axioms lift_dist
end ADM.Slice.FiberSum
