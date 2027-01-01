import GowdyVolumeShiftDerivative
import GowdyArealWindowTail

/-! # Removing a shrinking interval around zero momentum

Every cutoff vector is divisible by momentum in the Hilbert space.
These vectors converge to the original vector in norm, while the
norms of the divided vectors need not be uniformly bounded. -/

noncomputable section
namespace ADM.Gowdy.VolumeShift
open History ArealFree ArealFourier MeasureTheory Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealWindow

theorem divide {a : ℝ} (ha : 0 < a) (x : Kin E) :
    ∃ z : Kin E, ∀ᵐ k : ℝ, (k:ℂ) • z k = event (lastEvent a) x k := by
  let y := event (lastEvent a) x
  let g := fun k : ℝ => (k:ℂ)⁻¹ • y k
  have hg : MemLp g 2 (volume : Measure ℝ) := by
    have hm : Measurable (fun k : ℝ => (k:ℂ)⁻¹) := Complex.continuous_ofReal.measurable.inv
    refine (Lp.memLp y).of_le_mul (c := a⁻¹)
      (hm.aestronglyMeasurable.smul (Lp.memLp y).1) ?_
    filter_upwards [event_ae (lastEvent a) x] with k hk
    change y k = _ at hk
    rw [show g k = (k:ℂ)⁻¹ • y k from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    by_cases h : a ≤ |k|
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ ha h) (norm_nonneg _)
    rw [hk,indicator_of_notMem (show k ∉ {p : ℝ | a ≤ |p|} from h),norm_zero,mul_zero,mul_zero]
  refine ⟨hg.toLp g,?_⟩
  filter_upwards [hg.coeFn_toLp,event_ae (lastEvent a) x] with k hk he
  rw [hk]
  change (k:ℂ) • ((k:ℂ)⁻¹ • y k) = y k
  by_cases h : k = 0
  · subst k
    change y 0 = _ at he
    rw [he,indicator_of_notMem (show (0:ℝ) ∉ {p : ℝ | a ≤ |p|} by simpa using ha.not_ge),
      smul_zero,smul_zero]
  rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]

def cutoff (n : ℕ) (x : Kin E) : Kin E := event (lastEvent (1 / ((n:ℝ)+1))) x

theorem cutoff_divide (n : ℕ) (x : Kin E) :
    ∃ z : Kin E, ∀ᵐ k : ℝ, (k:ℂ) • z k = cutoff n x k :=
  divide (by positivity : 0 < 1 / ((n:ℝ)+1)) x

theorem cutoff_tendsto (x : Kin E) : Tendsto (fun n => cutoff n x) atTop (𝓝 x) := by
  refine strong (fun n => event_ae (lastEvent (1 / ((n:ℝ)+1))) x) ?_ ?_
  · intro n
    exact Eventually.of_forall fun k => norm_indicator_le_norm_self _ _
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  filter_upwards [hne] with k hk
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (abs_pos.mpr hk))] with n hn
  exact (indicator_of_mem (show k ∈ {p : ℝ | 1 / ((n:ℝ)+1) ≤ |p|} from hn.le) _).symm

theorem dense :
    Dense {x : Kin E | ∃ z : Kin E, ∀ᵐ k : ℝ, (k:ℂ) • z k = x k} :=
  fun x => mem_closure_of_tendsto (cutoff_tendsto x) (Eventually.of_forall fun n => cutoff_divide n x)

variable [CompleteSpace E]

theorem cutoff_derivative (n : ℕ) (x : Kin E) :
    ∃ z : Kin E, (∀ᵐ k : ℝ, (k:ℂ) • z k = cutoff n x k) ∧
      ∀ s : ℝ, HasDerivAt (fun r => shift r (fourier z))
        (Complex.I • shift s (fourier (cutoff n x))) s := by
  obtain ⟨z,hz⟩ := cutoff_divide n x
  exact ⟨z,hz,derivative_at hz⟩

#print axioms divide
#print axioms cutoff
#print axioms cutoff_divide
#print axioms cutoff_tendsto
#print axioms dense
#print axioms cutoff_derivative

end ADM.Gowdy.VolumeShift
