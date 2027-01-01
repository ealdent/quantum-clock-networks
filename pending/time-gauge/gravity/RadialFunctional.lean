import RadialVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiating the actual smeared Hamiltonian in the sign test -/
noncomputable section
namespace Radial.Witness
open Gradient MeasureTheory Filter Set
open scoped Topology

/-- A uniform local bound for the difference quotients on a compact
interval. This avoids assuming differentiation under the integral. -/
private theorem local_bound (F : ℝ × ℝ → ℝ) (fz : ∀ x, F (0,x) = 0)
    (hc : ∀ x, ContDiffAt ℝ 1 F (0,x)) (k : Set ℝ) (hk : IsCompact k) :
    ∃ K : ℝ, ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ k,
      ContinuousAt (fun y => F (e,y)) x ∧ ‖F (e,x)‖ ≤ K * ‖e‖ := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, Eventually.of_forall fun _ x h => (notMem_empty x h).elim⟩
  · rintro s t hst ⟨K,hK⟩
    exact ⟨K, hK.mono fun _ h x hx => h x (hst hx)⟩
  · rintro s t ⟨K,hK⟩ ⟨L,hL⟩
    refine ⟨max K L, ?_⟩
    filter_upwards [hK, hL] with e he he'
    intro x hx
    rcases hx with hs | ht
    · exact ⟨(he x hs).1, (he x hs).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · exact ⟨(he' x ht).1, (he' x ht).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  · intro x _
    obtain ⟨K,t,ht,hf⟩ := (hc x).exists_lipschitzOnWith
    obtain ⟨U,V,ou,hu,ov,hv,sub⟩ := mem_nhds_prod_iff'.mp ht
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (ov.mem_nhds hv), K, ?_⟩
    filter_upwards [ou.mem_nhds hu] with e he
    intro y hy
    have near : t ∈ 𝓝 (e,y) :=
      mem_of_superset ((ou.prod ov).mem_nhds ⟨he, hy⟩) sub
    refine ⟨(hf.continuousOn.continuousAt near).comp
      (show ContinuousAt (fun z => (e,z)) y by fun_prop), ?_⟩
    have bound := hf.dist_le_mul _ (sub (show (e,y) ∈ U ×ˢ V from ⟨he,hy⟩))
      _ (sub (show ((0:ℝ),y) ∈ U ×ˢ V from ⟨hu,hy⟩))
    simpa [fz, Prod.dist_eq] using bound

private theorem interchange (F : ℝ × ℝ → ℝ) (fz : ∀ x, F (0,x) = 0)
    (hc : ∀ x, ContDiffAt ℝ 1 F (0,x)) (D : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt (fun e => F (e,x)) (D x) 0) :
    HasDerivAt (fun e => ∫ x in lo..hi, F (e,x)) (∫ x in lo..hi, D x) 0 := by
  obtain ⟨K,hK⟩ := local_bound F fz hc _ (isCompact_uIcc (a := lo) (b := hi))
  have hK' := hK.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, fz, intervalIntegral.integral_zero, sub_zero, smul_eq_mul]
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => K) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hK'] with e he
    have c : ContinuousOn (fun x => e⁻¹ * F (e,x)) (uIoc lo hi) :=
      fun x hx => (continuousAt_const.mul (he x (uIoc_subset_uIcc hx)).1).continuousWithinAt
    exact c.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hK', self_mem_nhdsWithin] with e he ne
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (show e ≠ 0 from ne)), mul_comm]
    exact (he x (uIoc_subset_uIcc hx)).2
  · refine Eventually.of_forall fun x _ => ?_
    simpa only [zero_add, fz, sub_zero, smul_eq_mul] using (hd x).tendsto_slope_zero

/-- C¹ dependence on x of each raw field and each derivative slot
needed by the density. Compatibility is given separately by Direction. -/
structure Smooth (z : ℝ → Raw) : Prop where
  r : ContDiff ℝ 1 (fun x => (z x).r)
  p : ContDiff ℝ 1 (fun x => (z x).p)
  k : ContDiff ℝ 1 (fun x => (z x).k)
  b : ContDiff ℝ 1 (fun x => (z x).b)
  f : ContDiff ℝ 1 (fun x => (z x).f)
  t : ContDiff ℝ 1 (fun x => (z x).t)
  rx : ContDiff ℝ 1 (fun x => (z x).rx)
  bx : ContDiff ℝ 1 (fun x => (z x).bx)
  fx : ContDiff ℝ 1 (fun x => (z x).fx)
  rxx : ContDiff ℝ 1 (fun x => (z x).rxx)

set_option maxHeartbeats 1200000 in
theorem functional_variation (σ : ℝ) {L : ℝ → Lapse} (hl : Realizes L)
    (ends : ∀ x, x = lo ∨ x = hi → (L x).n = 0 ∧ (L x).d = 0)
    (cl : ContDiff ℝ 1 (fun x => (L x).n)) (dd : Continuous (fun x => (L x).dd))
    {z : ℝ → Raw} (hz : Direction z) (cs : Smooth z) :
    HasDerivAt (fun e => ∫ x in lo..hi, (L x).n * bare σ (perturbed x (z x) e))
      (∫ x in lo..hi, (grad (field σ x) jet (L x)).pair (vector (z x))) 0 := by
  have cn := cl.continuous
  have cd : Continuous (fun x => (L x).d) := continuous_iff_continuousAt.2
    fun x => (hl x).2.continuousAt
  have cr := cs.r.continuous
  have cp := cs.p.continuous
  have ck := cs.k.continuous
  have cb := cs.b.continuous
  have cf := cs.f.continuous
  have ct := cs.t.continuous
  have cu := cs.rx.continuous
  have cw := cs.fx.continuous
  have cu' := cs.rxx.continuous
  have hi₁ : Continuous (fun x => (L x).n * first σ x (z x)) := by
    simp only [first, c, g]
    fun_prop
  have hi₂ : Continuous (fun x => (grad (field σ x) jet (L x)).pair (vector (z x))) := by
    simp only [derivative_agrees, euler, Grad.pair, vector, Lg1, Lc1, Lc2, c, g]
    fun_prop
  rw [← integrated_variation σ hl ends hz (hi₁.intervalIntegrable _ _) (hi₂.intervalIntegrable _ _)]
  refine interchange (fun y => (L y.2).n * bare σ (perturbed y.2 (z y.2) y.1))
    (fun x => by simp [(background σ x (z x)).1]) ?_ _
    (fun x => (direct_variation σ x (z x)).const_mul (L x).n)
  intro x
  have lift {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) :
      ContDiffAt ℝ 1 (fun y : ℝ × ℝ => f y.2) (0,x) :=
    (h.comp contDiff_snd).contDiffAt
  have L₁ := lift cl
  have R₁ := lift cs.r
  have P₁ := lift cs.p
  have K₁ := lift cs.k
  have B₁ := lift cs.b
  have F₁ := lift cs.f
  have T₁ := lift cs.t
  have U₁ := lift cs.rx
  have B₂ := lift cs.bx
  have F₂ := lift cs.fx
  have U₂ := lift cs.rxx
  simp only [bare, perturbed, line, c, g, V]
  fun_prop (disch := norm_num)

/-- The first variation of the Hamiltonian with lapse M for arbitrary
smooth directions identifies the gradient generating the test motion. -/
theorem variation_M (σ : ℝ) {z : ℝ → Raw} (hz : Direction z) (cs : Smooth z) :
    HasDerivAt (fun e => ∫ x in lo..hi, (M x).n * bare σ (perturbed x (z x) e))
      (∫ x in lo..hi, (euler σ x (M x)).pair (vector (z x))) 0 := by
  simp_rw [← derivative_agrees]
  exact functional_variation σ test_lapses.2 (fun x hx => (boundary x hx).2.2)
    (by simp only [M, N, q]; fun_prop) (by simp only [M, N, q, dq]; fun_prop) hz cs

/-- Hamiltonian tangent of H[M] on the background, with derivative
slots obtained by ordinary differentiation of the variations. -/
def generator (σ : ℝ) (x : ℝ) : Raw :=
  let E := fun y => euler σ y (M y)
  ⟨(E x).p, -(E x).r, (E x).b, -(E x).k, (E x).t, -(E x).f,
    deriv (fun y => (E y).p) x, deriv (fun y => -(E y).k) x,
    deriv (fun y => (E y).t) x, deriv (deriv (fun y => (E y).p)) x⟩

open scoped ContDiff in
theorem generator_regular (σ : ℝ) : Direction (generator σ) ∧ Smooth (generator σ) := by
  have hr : ContDiff ℝ ∞ (fun x => (euler σ x (M x)).p) := by
    simp only [euler, M, N, q, g]
    fun_prop
  have hb : ContDiff ℝ ∞ (fun x => -(euler σ x (M x)).k) := by
    simp only [euler, M, N, q, g]
    fun_prop
  have hf : ContDiff ℝ ∞ (fun x => (euler σ x (M x)).t) := by
    simp only [euler, M, N, q, c]
    fun_prop
  have hu := (contDiff_infty_iff_deriv.mp hr).2
  have lower {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := h.of_le (by simp)
  refine ⟨fun x => ⟨((contDiff_infty_iff_deriv.mp hr).1 x).hasDerivAt,
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt,
    ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt,
    ((contDiff_infty_iff_deriv.mp hb).1 x).hasDerivAt⟩,
    ⟨lower hr, ?_, ?_, lower hb, lower hf, ?_, lower hu,
     lower (contDiff_infty_iff_deriv.mp hb).2, lower (contDiff_infty_iff_deriv.mp hf).2,
     lower (contDiff_infty_iff_deriv.mp hu).2⟩⟩
  all_goals simp only [generator, euler, Lg1, Lc1, Lc2, M, N, q, dq, c, g]
  all_goals fun_prop

def displaced (σ e : ℝ) : ℝ :=
  ∫ x in lo..hi, (N x).n * bare σ (perturbed x (generator σ x) e)

/-- The integral of the canonical bracket is the derivative of the raw
smeared second-order Hamiltonian along the other Hamiltonian's tangent. -/
theorem bracket_derivative (σ : ℝ) :
    HasDerivAt (displaced σ) (∫ x in lo..hi, integrand σ x) 0 := by
  obtain ⟨hd,hs⟩ := generator_regular σ
  have h := functional_variation σ test_lapses.1
    (fun x hx => ⟨(boundary x hx).1, (boundary x hx).2.1⟩)
    (by simp only [N, q]; fun_prop) (by simp only [N, q, dq]; fun_prop) hd hs
  have he (x : ℝ) :
      (grad (field σ x) jet (N x)).pair (vector (generator σ x)) = integrand σ x := by
    unfold integrand
    rw [derivative_agrees σ x (M x)]
    simp only [Grad.pair, vector, generator, pb]
    ring
  simp_rw [he] at h
  exact h

/-- An independent statement in terms of the raw integrals. Both
constraints vanish initially. Only the minus sign moves H[N] to first order. -/
theorem actual_sign_test : 0 < deriv (displaced (-1)) 0 ∧ deriv (displaced 1) 0 = 0 := by
  rw [(bracket_derivative (-1)).deriv, (bracket_derivative 1).deriv]
  exact sign_test.2

#print axioms functional_variation
#print axioms variation_M
#print axioms generator_regular
#print axioms bracket_derivative
#print axioms actual_sign_test

end Radial.Witness
