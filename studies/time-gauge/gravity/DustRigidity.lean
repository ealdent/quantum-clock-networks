import DustKernel
import DustUnique
import DustUniform

/-!
# Spatially invariant data distinguish uniform and local dust profiles

The first coefficient detects the lapse, and the commutator with a
prescribed shift detects each directional derivative of that lapse.
The combined profile and field constraint still holds for the solution.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (N : R) {p : Wave}

/-- The lapse is detectable on each individual nonzero polynomial wave. -/
theorem H_apply_eq_zero_iff (hp : p ≠ 0) : H u Λ N p = 0 ↔ N = 0 := by
  constructor
  · intro e
    by_contra h
    exact hp (H_injective u Λ N h (e.trans (map_zero _).symm))
  · rintro rfl
    rw [H_zero, LinearMap.zero_apply]

theorem H_lapse_injective (hp : p ≠ 0) : Function.Injective (fun M => H u Λ M p) := by
  intro a b h
  apply sub_eq_zero.mp
  apply (H_apply_eq_zero_iff u Λ (a-b) hp).mp
  change (prescribedH u Λ (a-b)) p = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem H_spatial_iff (h : p ∈ spatialKernel) (hp : p ≠ 0) :
    H u Λ N p ∈ spatialKernel ↔ ∀ X, chart.dir X N = 0 := by
  rw [mem_spatialKernel]
  apply forall_congr'
  intro X
  rw [spatial_response u Λ N h, smul_eq_zero, or_iff_right Complex.I_ne_zero,
    H_apply_eq_zero_iff u Λ _ hp]

/-- Vanishing along all shifts means spatial constancy on this torus. -/
theorem all_dir_zero_iff : (∀ X, chart.dir X N = 0) ↔ ∃ c : ℝ, N = constR R c := by
  constructor
  · intro h
    have hd (i : I) : chart.d i N = 0 := by
      simpa only [Positivity.axis_dir, one_mul] using h (Positivity.axisShift i 1)
    refine ⟨eval 0 N, eval_ext fun x => ?_⟩
    change eval x N = eval 0 N
    have diff : Differentiable ℝ (fun y => eval y N) := (smooth N).differentiable (by simp)
    refine is_const_of_fderiv_eq_zero diff ?_ x 0
    intro y
    apply ContinuousLinearMap.ext
    intro v
    have e : ∑ i, v i • axis i = v := by
      funext i
      simp [axis, Finset.sum_apply]
    rw [← e, map_sum]
    simp only [map_smul, ← d_eval, hd, map_zero, smul_zero, Finset.sum_const_zero,
      ContinuousLinearMap.zero_apply]
  · rintro ⟨c, rfl⟩ X
    exact dir_const X c

theorem H_spatial_iff_const (h : p ∈ spatialKernel) (hp : p ≠ 0) :
    H u Λ N p ∈ spatialKernel ↔ ∃ c : ℝ, N = constR R c :=
  (H_spatial_iff u Λ N h hp).trans (all_dir_zero_iff N)

namespace Dust
open DustSeries Finset
variable (T : R)

theorem invariant_iff_mem : Invariant p ↔ p ∈ spatialKernel := by
  rw [Invariant, mem_spatialKernel]
  apply forall_congr'
  intro X
  rw [spatial_apply, smul_eq_zero, or_iff_right Complex.I_ne_zero]

theorem history_first (p : Wave) : history u Λ T p 1 = -Complex.I • H u Λ T p := by
  rw [history, radial_succ, DustSeries.act]
  simp only [Nat.cast_zero, zero_add, inv_one, one_smul, Nat.antidiagonal_zero, sum_singleton,
    radial_zero, push, weight_0, mul_one, gen_apply, localH_const]

theorem history_first_injective (hp : p ≠ 0) :
    Function.Injective (fun M => history u Λ M p 1) := by
  intro a b h
  change history u Λ a p 1 = history u Λ b p 1 at h
  rw [history_first, history_first] at h
  exact H_lapse_injective u Λ hp (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) h)

theorem history_first_spatial_iff (h : p ∈ spatialKernel) (hp : p ≠ 0) :
    history u Λ T p 1 ∈ spatialKernel ↔ ∀ X, chart.dir X T = 0 := by
  rw [history_first, spatialKernel.smul_mem_iff (neg_ne_zero.mpr Complex.I_ne_zero)]
  exact H_spatial_iff u Λ T h hp

theorem history_sine_not_spatial (h : p ∈ spatialKernel) (hp : p ≠ 0) :
    history u Λ (sn 0) p 1 ∉ spatialKernel := by
  intro h₁
  have e := (history_first_spatial_iff u Λ (sn 0) h hp).mp h₁ (Positivity.axisShift 0 1)
  rw [Positivity.axis_dir, one_mul, d_sn, if_pos rfl] at e
  have a := congrArg (eval 0) e
  simp at a

/-- The spatial field constraint alone holds coefficientwise precisely
on the uniform profiles, for nonzero invariant initial data. -/
theorem history_spatial_iff_const (h : p ∈ spatialKernel) (hp : p ≠ 0) :
    (∀ n, history u Λ T p n ∈ spatialKernel) ↔ ∃ c : ℝ, T = constR R c := by
  constructor
  · intro a
    exact (all_dir_zero_iff T).mp ((history_first_spatial_iff u Λ T h hp).mp (a 1))
  · rintro ⟨c, rfl⟩ n
    have hc : constR R c = c • (1 : R) := (Algebra.algebraMap_eq_smul_one c)
    rw [hc, history_scale, real_wave, uniform_power]
    apply spatialKernel.smul_mem
    apply spatialKernel.smul_mem
    rw [← reducedH_pow_apply u Λ n (⟨p, h⟩ : spatialKernel)]
    exact Subtype.property _

variable {u Λ} {q : R → ℕ → Wave}
theorem Solution.first_spatial_iff (h : Solution u Λ q) (hq : q 0 0 ≠ 0) :
    q T 1 ∈ spatialKernel ↔ ∃ c : ℝ, T = constR R c := by
  rw [h.classify T, history_first_spatial_iff u Λ T (invariant_iff_mem.mp h.invariant) hq,
    all_dir_zero_iff]

theorem Solution.spatial_iff_const (h : Solution u Λ q) (hq : q 0 0 ≠ 0) :
    (∀ n, q T n ∈ spatialKernel) ↔ ∃ c : ℝ, T = constR R c := by
  rw [h.classify T]
  exact history_spatial_iff_const u Λ T (invariant_iff_mem.mp h.invariant) hq

#print axioms H_apply_eq_zero_iff
#print axioms H_lapse_injective
#print axioms H_spatial_iff
#print axioms all_dir_zero_iff
#print axioms H_spatial_iff_const
#print axioms invariant_iff_mem
#print axioms history_first
#print axioms history_first_injective
#print axioms history_first_spatial_iff
#print axioms history_sine_not_spatial
#print axioms history_spatial_iff_const
#print axioms Solution.first_spatial_iff
#print axioms Solution.spatial_iff_const
end Dust
end ADM.Quantum
