import TorusAntiWickGlobalOperator

/-! # Mixed Gaussian moments determine all one-dimensional moments -/
noncomputable section
namespace ADM.Quantum.Osgood.GaussianDensity
open MeasureTheory
open scoped ComplexConjugate
open AntiWick.Infinite (law coeff_mem coeff_finite)
open Bargmann (mono mono_cons mono_zero coherentCoeff weight weight_pos)

variable {κ : Type}

/-- Keep integrability with each vanishing integral so linearity can be used at every step. -/
private def Vanishes (f : (κ → ℂ) → ℂ) : Prop :=
  Integrable f (law κ) ∧ (∫ z, f z ∂law κ) = 0

private theorem Vanishes.const_mul {f : (κ → ℂ) → ℂ} (hf : Vanishes f) (a : ℂ) :
    Vanishes (fun z => a * f z) :=
  ⟨hf.1.const_mul a, by rw [integral_const_mul, hf.2, mul_zero]⟩

private theorem Vanishes.add {f g : (κ → ℂ) → ℂ} (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private theorem plane_linear (q : StrongDual ℝ ℂ) :
    ∃ a b : ℂ, ∀ x : ℂ, (q x : ℂ) = a * x + b * conj x := by
  refine ⟨(q 1 : ℂ) / 2 + (q Complex.I : ℂ) / (2 * Complex.I),
    (q 1 : ℂ) / 2 - (q Complex.I : ℂ) / (2 * Complex.I), fun x => ?_⟩
  have hx : q x = x.re * q 1 + x.im * q Complex.I := by
    calc
      _ = q (x.re • (1 : ℂ) + x.im • Complex.I) := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hx, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.re_eq_add_conj,
    Complex.im_eq_sub_conj]
  ring

variable [Fintype κ] [DecidableEq κ]

private theorem mul_dual (p : StrongDual ℝ (κ → ℂ)) {f : (κ → ℂ) → ℂ}
    (h : ∀ i, Vanishes (fun z => z i * f z))
    (hc : ∀ i, Vanishes (fun z => conj (z i) * f z)) :
    Vanishes (fun z => (p z : ℂ) * f z) := by
  let q (i : κ) := p.comp (ContinuousLinearMap.single ℝ (fun _ : κ => ℂ) i)
  let g (i : κ) (z : κ → ℂ) := (q i (z i) : ℂ) * f z
  have hg (i : κ) : Vanishes (g i) := by
    obtain ⟨a, b, hab⟩ := plane_linear (q i)
    simp only [g, hab, add_mul, mul_assoc]
    exact ((h i).const_mul a).add ((hc i).const_mul b)
  have he (z : κ → ℂ) : (p z : ℂ) * f z = ∑ i, g i z := by
    unfold g q
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ContinuousLinearMap.sum_comp_single]
  simp_rw [he]
  exact ⟨integrable_finset_sum _ fun i _ => (hg i).1, by
    rw [integral_finset_sum _ fun i _ => (hg i).1]
    exact Finset.sum_eq_zero fun i _ => (hg i).2⟩

/-- The mixed monomial has the same absolute value as the holomorphic monomial
with the two occupation multisets added. -/
private theorem mixed_mem (μ ν : Multiset κ) :
    MemLp (fun z => mono μ z * conj (mono ν z)) 2 (law κ) := by
  have hm (a : Multiset κ) : Continuous (mono a) :=
    (Bargmann.mono_smooth a).continuous.comp
      (show Continuous (fun z : κ → ℂ => ((0, z) : Bargmann.Phase κ)) from
        continuous_const.prodMk continuous_id)
  refine ((coeff_mem (μ + ν)).mul_const (weight (μ + ν) : ℂ)).of_le
    ((hm μ).mul (hm ν).star).aestronglyMeasurable ?_
  filter_upwards with z
  have hn : (weight (μ + ν) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos _).ne'
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj, coeff_finite, coherentCoeff,
    norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  simp only [mono, Multiset.map_add, Multiset.prod_add, norm_mul, le_refl]

theorem dual_moments (w : Lp ℂ 2 (law κ))
    (hw : ∀ μ ν : Multiset κ, (∫ z, mono μ z * conj (mono ν z) * w z ∂law κ) = 0)
    (p : StrongDual ℝ (κ → ℂ)) (n : ℕ) :
    (∫ z, (p z : ℂ) ^ n * w z ∂law κ) = 0 := by
  have h (k : ℕ) (μ ν : Multiset κ) :
      Vanishes (fun z => (p z : ℂ) ^ k * (mono μ z * conj (mono ν z) * w z)) := by
    induction k generalizing μ ν with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨(mixed_mem μ ν).integrable_mul (Lp.memLp w), hw μ ν⟩
    | succ k ih =>
      simp_rw [pow_succ', mul_assoc]
      apply mul_dual p
      · intro i
        convert ih (i ::ₘ μ) ν using 1
        funext z
        rw [mono_cons]
        ring
      · intro i
        convert ih μ (i ::ₘ ν) using 1
        funext z
        rw [mono_cons, map_mul]
        ring
  simpa only [mono_zero, map_one, one_mul] using (h n 0 0).2

#print axioms dual_moments

end ADM.Quantum.Osgood.GaussianDensity
