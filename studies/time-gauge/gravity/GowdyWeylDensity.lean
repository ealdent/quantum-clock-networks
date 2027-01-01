import GowdyWeylAction
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Density of a full-support Weyl orbit

Only modulations are needed. Uniqueness for integrable complex densities
follows by reducing to characteristic functions of finite positive measures.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private def density (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (g x))

private theorem char_density {g : ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ x, 0 ≤ g x) (p : ℝ) :
    charFun (density g) p = ∫ x : ℝ, phase (p*x) * (g x : ℂ) := by
  rw [charFun_apply_real,density,integral_withDensity_eq_integral_toReal_smul₀
    hg.aemeasurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hn x), Complex.real_smul,phase,Complex.ofReal_mul,mul_comm]

private theorem int_phase {g : ℝ → ℂ} (hg : Integrable g) (p : ℝ) :
    Integrable (fun x => phase (p*x) * g x) :=
  hg.bdd_mul (phase_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    ⟨1,fun _ => (phase_norm _).le⟩

private theorem real_zero {g : ℝ → ℝ} (hg : Integrable g)
    (hz : ∀ p, (∫ x, phase (p*x) * (g x : ℂ)) = 0) :
    ∀ᵐ x ∂volume, g x = 0 := by
  let a := fun x => ‖g x‖ + g x
  let b := fun x => ‖g x‖
  have ha : Integrable a := hg.norm.add hg
  have hb : Integrable b := hg.norm
  have hna (x) : 0 ≤ a x := by
    simp only [a,Real.norm_eq_abs]
    linarith [neg_le_abs (g x)]
  have hnb (x) : 0 ≤ b x := norm_nonneg _
  letI : IsFiniteMeasure (density a) := isFiniteMeasure_withDensity_ofReal ha.2
  letI : IsFiniteMeasure (density b) := isFiniteMeasure_withDensity_ofReal hb.2
  have he : density a = density b := by
    apply Measure.ext_of_charFun
    funext p
    rw [char_density ha hna, char_density hb hnb]
    simp only [a,b,Complex.ofReal_add,mul_add]
    erw [integral_add (int_phase hb.ofReal p) (int_phase hg.ofReal p), hz p,add_zero]
    rfl
  have h := (withDensity_eq_iff_of_sigmaFinite ha.aemeasurable.ennreal_ofReal
    hb.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [h] with x hx
  have e := (ENNReal.ofReal_eq_ofReal_iff (hna x) (hnb x)).mp hx
  simpa only [a,b,add_eq_left] using e

theorem fourier_zero {f : ℝ → ℂ} (hf : Integrable f)
    (hz : ∀ p, (∫ x, phase (p*x) * f x) = 0) :
    ∀ᵐ x ∂volume, f x = 0 := by
  have hi : Integrable (fun x => star (f x)) := by
    apply hf.mono hf.1.star
    exact ae_of_all _ fun x => (norm_star _).le
  have hc (p : ℝ) : (∫ x, phase (p*x) * star (f x)) = 0 := by
    calc
      _ = ∫ x, (starRingEnd ℂ) (phase (-p*x) * f x) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change _ = star _
          rw [star_mul,phase_star,neg_mul,neg_neg,mul_comm])
      _ = 0 := by rw [integral_conj,hz,map_zero]
  have hr : ∀ᵐ x ∂volume, (f x).re = 0 := by
    apply real_zero (g := fun x => (f x).re) hf.re
    intro p
    simp only [Complex.re_eq_add_conj,← mul_div_assoc,mul_add]
    erw [integral_div,integral_add (int_phase hf p) (int_phase hi p),hz,hc]
    simp
  have hm : ∀ᵐ x ∂volume, (f x).im = 0 := by
    apply real_zero (g := fun x => (f x).im) hf.im
    intro p
    simp only [Complex.im_eq_sub_conj,← mul_div_assoc,mul_sub]
    erw [integral_div,integral_sub (int_phase hf p) (int_phase hi p),hz,hc]
    simp
  filter_upwards [hr,hm] with x hx hy
  exact Complex.ext hx hy

def orbit (g : H) (z : ℝ × ℝ) := W z.1 z.2 g

theorem cyclic {g : H} (hne : ∀ᵐ x ∂volume, g x ≠ 0) :
    (Submodule.span ℂ (Set.range (orbit g))).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (Set.range (orbit g))
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have hz (p : ℝ) : (∫ x, phase (p*x) * ⟪g x,w x⟫_ℂ) = 0 := by
      have ht : ⟪W 0 (-p) g,w⟫_ℂ = 0 := (K.mem_orthogonal w).mp hw _ (Submodule.subset_span
        ⟨(0,-p),rfl⟩)
      rw [← ht,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [W_ae 0 (-p) g] with x hx
      simp only [hx,action,zero_div,sub_zero,RCLike.inner_apply']
      change _ = star (_ * _) * _
      rw [star_mul,phase_star,neg_mul,neg_neg,mul_comm (star (g x)),mul_assoc]
      rfl
    have hzero := fourier_zero (L2.integrable_inner g w) hz
    change w = 0
    apply Lp.ext
    filter_upwards [hzero,hne,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hn h0
    rw [RCLike.inner_apply'] at hx
    rw [h0]
    exact (mul_eq_zero.mp hx).resolve_left (by simpa using hn)
  change K.topologicalClosure = ⊤
  rw [← K.orthogonal_orthogonal_eq_closure, he]
  simp

#print axioms fourier_zero
#print axioms cyclic
end ADM.Gowdy.Weyl
