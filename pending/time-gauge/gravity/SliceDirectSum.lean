import SliceDirectSumLift
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Diagonal spatial translations on a direct sum of copies of one Hilbert space -/
noncomputable section
namespace ADM.Slice.FiberSum
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1050000

variable {ι E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def diag (ι : Type) (U : X → K →ₗᵢ[ℂ] K) (d : X) : Space ι K →ₗᵢ[ℂ] Space ι K where
  toFun v := ⟨fun i => U d (v i),by
    apply memℓp_gen
    simpa only [LinearIsometry.norm_map] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp v))⟩
  map_add' v w := lp.ext (funext fun i => map_add (U d) (v i) (w i))
  map_smul' c v := lp.ext (funext fun i => map_smul (U d) c (v i))
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) v]
    apply congrArg (fun s : ℝ => s ^ (1 / ENNReal.toReal 2))
    apply tsum_congr
    intro i
    change ‖U d (v i)‖ ^ ENNReal.toReal 2 = _
    rw [LinearIsometry.norm_map]

variable {U : X → K →ₗᵢ[ℂ] K}

@[simp] theorem diag_apply (U : X → K →ₗᵢ[ℂ] K) (d : X) (v : Space ι K) (i : ι) :
    diag ι U d v i = U d (v i) := rfl

theorem diag_zero (h : ∀ v, U 0 v = v) (v : Space ι K) : diag ι U 0 v = v :=
  lp.ext (funext fun i => h (v i))

theorem diag_add (h : ∀ d x v, U (d+x) v = U d (U x v)) (d x : X) (v : Space ι K) :
    diag ι U (d+x) v = diag ι U d (diag ι U x v) :=
  lp.ext (funext fun i => h d x (v i))

theorem diag_fixed (h : ∀ {v : K}, (∀ d, U d v = v) → v = 0)
    {v : Space ι K} (hv : ∀ d, diag ι U d v = v) : v = 0 := by
  apply lp.ext
  funext i
  exact h (v:=v i) fun d => congrArg (fun w : Space ι K => w i) (hv d)

theorem diag_lift {a b : ι → E →L[ℂ] K} (ha : Summable fun i => ‖a i‖^2)
    (hb : Summable fun i => ‖b i‖^2) {d : X} {v w : E}
    (h : ∀ i, U d (a i v) = b i w) :
    diag ι U d (lift a ha v) = lift b hb w := lp.ext (funext h)

/-- Pointwise strong continuity suffices, without a uniform modulus on the fibers. -/
theorem diag_continuous (h : ∀ u : K, Continuous fun d => U d u) (v : Space ι K) :
    Continuous (fun d : X => diag ι U d v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f : ι → X → ℝ := fun i d => ‖U d (v i) - U x (v i)‖^2
  have hf (i : ι) : Continuous (f i) := ((h (v i)).sub continuous_const).norm.pow 2
  have hs : Summable (fun i => ‖v i‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num)
  have hb (i : ι) (d : X) : ‖f i d‖ ≤ 4 * ‖v i‖^2 := by
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := norm_sub_le (U d (v i)) (U x (v i))
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by nlinarith)
  have he : (fun d : X => ∑' i, f i d) = (fun d : X => ‖diag ι U d v - diag ι U x v‖^2) := by
    funext d
    change ∑' i, ‖(diag ι U d v - diag ι U x v) i‖^2 = ‖diag ι U d v - diag ι U x v‖^2
    simpa using (lp.norm_rpow_eq_tsum (p:=2) (by norm_num)
      (diag ι U d v - diag ι U x v)).symm
  have hc := continuous_tsum hf (hs.mul_left 4) hb
  rw [he] at hc
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hc.tendsto x).sqrt
  simpa only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (le_refl 0)] using ht

open TopologicalSpace

theorem separable (ι K : Type) [Countable ι] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [SeparableSpace K] : SeparableSpace (Space ι K) := by
  classical
  let S : Set (Space ι K) := ⋃ i : ι, range (lp.single (E:=fun _ : ι => K) 2 i)
  have hs : IsSeparable S := IsSeparable.iUnion fun i => isSeparable_range
    (lp.isometry_single (E:=fun _ : ι => K) (p:=2) i).continuous
  have he : closure (↑(Submodule.span ℂ S) : Set (Space ι K)) = univ := by
    apply eq_univ_of_forall
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) v) ?_
    refine Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.subset_span (mem_iUnion.mpr ⟨i,v i,rfl⟩)
  have h := (hs.span (R:=ℂ)).closure
  rw [he] at h
  exact isSeparable_univ_iff.mp h

#print axioms diag_apply
#print axioms diag_add
#print axioms diag_zero
#print axioms diag_fixed
#print axioms diag_lift
#print axioms diag_continuous
#print axioms separable
end ADM.Slice.FiberSum
