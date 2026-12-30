import ModularTime.BackTransfer

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

abbrev AnalyticLine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :=
  AnalyticOnNhd ℝ f univ

theorem re_line {f : ℝ → ℂ} (hf : AnalyticLine f) : AnalyticLine (fun t => (f t).re) :=
  (Complex.reCLM.analyticOnNhd univ).comp hf (mapsTo_univ _ _)

theorem im_line {f : ℝ → ℂ} (hf : AnalyticLine f) : AnalyticLine (fun t => (f t).im) :=
  (Complex.imCLM.analyticOnNhd univ).comp hf (mapsTo_univ _ _)

theorem lift_line {f : ℝ → ℝ} (hf : AnalyticLine f) : AnalyticLine (fun t => (f t:ℂ)) :=
  (Complex.ofRealCLM.analyticOnNhd univ).comp hf (mapsTo_univ _ _)

theorem sq_line {f : ℝ → ℂ} (hf : AnalyticLine f) : AnalyticLine (fun t => ‖f t‖^2) := by
  simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact ((re_line hf).mul (re_line hf)).add ((im_line hf).mul (im_line hf))

theorem sum_line {I : Type*} [Fintype I] (f : I → ℝ → ℂ)
    (h : ∀ i, AnalyticLine (f i)) : AnalyticLine (fun t => ∑ i, f i t) := by
  have e : (fun t => ∑ i, f i t) = ∑ i, f i := by
    funext t
    rw [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum Finset.univ (fun i _ => h i)


variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {n : ℕ}

theorem at_vector (L : (Fin n → ℝ) →L[ℝ] K) (v : Fin n → ℝ) :
    L v = ∑ i, (v i:ℂ) • L (Pi.basisFun ℝ (Fin n) i) := by
  have h := congrArg L ((Pi.basisFun ℝ (Fin n)).sum_repr v)
  simpa only [Pi.basisFun_repr,map_sum,map_smul,Complex.coe_smul] using h.symm

theorem cross_line (L : (Fin n → ℝ) →L[ℝ] K) (M : K →ₗ[ℂ] K)
    (v w : ℝ → Fin n → ℝ)
    (hv : ∀ i, AnalyticLine (fun t => v t i)) (hw : ∀ i, AnalyticLine (fun t => w t i)) :
    AnalyticLine (fun t => ⟪L (v t),M (L (w t))⟫_ℂ) := by
  let e := Pi.basisFun ℝ (Fin n)
  simp only [at_vector L (v _), at_vector L (w _),map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact sum_line (fun j t => (w t j:ℂ) * ∑ i, (v t i:ℂ) * ⟪L (e i),M (L (e j))⟫_ℂ)
    (fun j => (lift_line (hw j)).mul (sum_line (fun i t =>
      (v t i:ℂ) * ⟪L (e i),M (L (e j))⟫_ℂ)
      (fun i => (lift_line (hv i)).mul analyticOnNhd_const)))

end ModularTime.ReturnTest

