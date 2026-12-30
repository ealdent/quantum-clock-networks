import ModularTime.Spectroscopy
import ModularTime.RateRepair
import Mathlib.Analysis.Calculus.MeanValue

/-! Two local estimates for the stability proof. A twice differentiable
test with zero value and derivative vanishes to at least second order.
A map with an injective differential on a finite dimensional domain
controls displacement from the base point. -/
namespace ModularTime.Stability
open Set Filter Topology Metric Asymptotics
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : E → G} {x : E}

theorem vanishing (h : ContDiff ℝ 2 f) (a : f x = 0)
    (b : HasFDerivAt f (0 : E →L[ℝ] F) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖y-x‖^2 := by
  have d : Differentiable ℝ (fderiv ℝ f) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  obtain ⟨C,p,w⟩ := (d x).isBigO_sub.exists_pos
  have e : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ ≤ C*‖y-x‖ := by
    simpa only [b.fderiv,sub_zero] using (isBigOWith_iff.mp w)
  obtain ⟨r,rp,s⟩ := nhds_basis_closedBall.mem_iff.mp e
  refine ⟨C,p,?_⟩
  filter_upwards [closedBall_mem_nhds x rp] with y hy
  have l : ∀ z ∈ closedBall x ‖y-x‖, ‖fderiv ℝ f z‖ ≤ C*‖y-x‖ := by
    intro z hz
    rw [← dist_eq_norm] at hz
    have zz : ‖fderiv ℝ f z‖ ≤ C*‖z-x‖ := s (closedBall_subset_closedBall (mem_closedBall.mp hy) hz)
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at zz
    exact zz.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) p.le)
  have q := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.differentiable (by norm_num) z) l
    (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall x ‖y-x‖ by
      rw [mem_closedBall,dist_eq_norm])
  rwa [a,sub_zero,mul_assoc,← sq] at q

theorem lower [FiniteDimensional ℝ E] {A : E →L[ℝ] G}
    (d : HasFDerivAt g A x) (inj : Function.Injective A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖y-x‖ ≤ C*‖g y-g x‖ := by
  obtain ⟨K,p,h⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have k : 0 < (K:ℝ) := by exact_mod_cast p
  refine ⟨2*K, by positivity,?_⟩
  have o : (fun y => g y - g x - A (y-x)) =o[𝓝 x] (fun y => y-x) := d.isLittleO
  filter_upwards [o.def (show 0 < 1/(2*(K:ℝ)) by positivity)] with y e
  have v : ‖y-x‖ ≤ K*‖A (y-x)‖ := by
    simpa only [dist_eq_norm,map_sub] using h.le_mul_dist y x
  have z := norm_sub_le (g y-g x) (g y-g x-A (y-x))
  rw [sub_sub_cancel] at z
  change ‖g y-g x-A (y-x)‖ ≤ 1/(2*(K:ℝ))*‖y-x‖ at e
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at e
  nlinarith [mul_le_mul_of_nonneg_left z k.le]

theorem local_test [FiniteDimensional ℝ E] (h : ContDiff ℝ 2 f)
    (hf : f x = 0) (df : HasFDerivAt f (0 : E →L[ℝ] F) x)
    (hg : g x = 0) {A : E →L[ℝ] G} (dg : HasFDerivAt g A x) (inj : Function.Injective A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C*‖g y‖^2 := by
  obtain ⟨r,p,a⟩ := vanishing h hf df
  obtain ⟨s,q,b⟩ := lower dg inj
  refine ⟨r*s^2,by positivity,?_⟩
  filter_upwards [a,b] with y u v
  rw [hg,sub_zero] at v
  rw [mul_assoc,← mul_pow]
  exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) v 2) p.le)

end
end ModularTime.Stability
