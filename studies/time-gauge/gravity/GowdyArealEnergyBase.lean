import GowdyArealFree
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Weighted changes of variable for Hilbert-valued sections

Pullback by an injective real coordinate on a measurable domain, weighted
by the square root of its absolute Jacobian, preserves exactly the squared
norm on the image. Differentiability of the inverse carries null sets back.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
theorem integrable_norm_sq (x : Kin E) : Integrable (fun p => ‖x p‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)

theorem integral_norm_sq (x : Kin E) : (∫ p, ‖x p‖^2) = ‖x‖^2 := by
  apply Complex.ofReal_injective
  calc
    _ = ⟪x,x⟫_ℂ := by
      rw [← integral_complex_ofReal, L2.inner_def]
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      dsimp only
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x p)).symm
    _ = _ := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _

structure Branch where
  src : Set ℝ
  dst : Set ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  J : ℝ → ℝ
  ms : MeasurableSet src
  mf : Measurable f
  mj : Measurable J
  maps : MapsTo f src dst
  back : MapsTo g dst src
  left : LeftInvOn g f src
  right : RightInvOn g f dst
  dif : ∀ t ∈ src, HasDerivAt f (J t) t
  inv : DifferentiableOn ℝ g dst

namespace Branch
variable (b : Branch)

theorem image_eq : b.f '' b.src = b.dst :=
  (BijOn.mk b.maps b.left.injOn fun y hy => ⟨b.g y, b.back hy, b.right hy⟩).image_eq

theorem ae {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ t ∂volume, t ∈ b.src → P (b.f t) := by
  have hn : volume (b.dst ∩ {x | ¬P x}) = 0 :=
    measure_mono_null inter_subset_right (ae_iff.mp h)
  refine ae_iff.mpr (measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (b.inv.mono inter_subset_left) hn))
  intro t ht
  have hh := Classical.not_imp.mp (show ¬(t ∈ b.src → P (b.f t)) from ht)
  exact ⟨b.f t, ⟨b.maps hh.1, hh.2⟩, b.left hh.1⟩

def raw (x : Kin E) : ℝ → E :=
  b.src.indicator (fun t => (√|b.J t| : ℂ) • x (b.f t))

theorem raw_norm (x : Kin E) :
    (fun t => ‖b.raw x t‖^2) = b.src.indicator (fun t => |b.J t| • ‖x (b.f t)‖^2) := by
  funext t
  by_cases ht : t ∈ b.src
  · rw [raw, indicator_of_mem ht, indicator_of_mem ht, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt (abs_nonneg _),
      smul_eq_mul]
  simp [raw, ht]

theorem raw_mem (x : Kin E) : MemLp (b.raw x) 2 volume := by
  have hc : StronglyMeasurable (b.raw x) :=
    ((continuous_abs.measurable.comp b.mj).sqrt.complex_ofReal.stronglyMeasurable.smul
      (Lp.stronglyMeasurable x |>.comp_measurable b.mf)).indicator b.ms
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, raw_norm,
    integrable_indicator_iff b.ms]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul b.ms
    (fun t ht => (b.dif t ht).hasDerivWithinAt) b.left.injOn
    (fun p => ‖x p‖^2)).mp (integrable_norm_sq x).integrableOn

private def applyRaw (x : Kin E) : Kin E := (b.raw_mem x).toLp _

private theorem raw_ae (x : Kin E) : ⇑(b.applyRaw x) =ᵐ[volume] b.raw x :=
  (b.raw_mem x).coeFn_toLp

private theorem applyRaw_sq (x : Kin E) : ‖b.applyRaw x‖^2 = ∫ p in b.dst, ‖x p‖^2 := by
  have he : (∫ t, ‖b.applyRaw x t‖^2) = ∫ t, ‖b.raw x t‖^2 := by
    refine integral_congr_ae ?_
    filter_upwards [b.raw_ae x] with t ht
    rw [ht]
  rw [← integral_norm_sq, he, b.raw_norm x, integral_indicator b.ms, ← b.image_eq,
    integral_image_eq_integral_abs_deriv_smul b.ms
      (fun t ht => (b.dif t ht).hasDerivWithinAt) b.left.injOn]

private theorem applyRaw_bound (x : Kin E) : ‖b.applyRaw x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), b.applyRaw_sq, ← integral_norm_sq x]
  exact setIntegral_le_integral (integrable_norm_sq x) (ae_of_all _ fun _ => sq_nonneg _)

private def linear : Kin E →ₗ[ℂ] Kin E where
  toFun := b.applyRaw
  map_add' x y := by
    apply Lp.ext
    filter_upwards [b.raw_ae (x+y), Lp.coeFn_add (b.applyRaw x) (b.applyRaw y),
      b.raw_ae x, b.raw_ae y, b.ae (Lp.coeFn_add x y)] with t ht hu hv hw h
    rw [ht, hu, Pi.add_apply, hv, hw]
    by_cases hs : t ∈ b.src
    · simp only [raw, indicator_of_mem hs, h hs, Pi.add_apply, smul_add]
    simp [raw, hs]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [b.raw_ae (c • x), Lp.coeFn_smul c (b.applyRaw x),
      b.raw_ae x, b.ae (Lp.coeFn_smul c x)] with t ht hu hv h
    rw [RingHom.id_apply, ht, hu, Pi.smul_apply, hv]
    by_cases hs : t ∈ b.src
    · simp only [raw, indicator_of_mem hs, h hs, Pi.smul_apply]
      exact smul_comm _ _ _
    simp [raw, hs]

def pull : Kin E →L[ℂ] Kin E :=
  b.linear.mkContinuous 1 fun x => by rw [one_mul]; exact b.applyRaw_bound x

theorem pull_ae (x : Kin E) : ⇑(b.pull x) =ᵐ[volume] b.raw x := b.raw_ae x

theorem pull_sq (x : Kin E) : ‖b.pull x‖^2 = ∫ p in b.dst, ‖x p‖^2 := b.applyRaw_sq x

theorem pull_bound (x : Kin E) : ‖b.pull x‖ ≤ ‖x‖ := b.applyRaw_bound x

end Branch

#print axioms integrable_norm_sq
#print axioms integral_norm_sq
#print axioms Branch
#print axioms Branch.image_eq
#print axioms Branch.ae
#print axioms Branch.raw
#print axioms Branch.raw_norm
#print axioms Branch.raw_mem
#print axioms Branch.pull
#print axioms Branch.pull_ae
#print axioms Branch.pull_sq
#print axioms Branch.pull_bound

end ADM.Gowdy.ArealEnergy
