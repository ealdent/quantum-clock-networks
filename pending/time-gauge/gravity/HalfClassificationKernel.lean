import HalfClassificationRealize

/-!
# Exactly two kernels of normalized symmetric ADM realizations

A nonzero variance fibre is faithful on every cylinder polynomial.
The zero fibre is point evaluation. Consequently even an arbitrarily
small nonzero-variance component restores the minimal universal kernel.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Weight HalfFock HalfFock.Variance MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

theorem fibre_faithful (p : P) {t : ℝ≥0} (ht : t ≠ 0) (h : fibre p t = 0) : p = 0 := by
  have hx : Real.sqrt (t:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))).ne'
  have hp : rescale (Real.sqrt (t:ℝ)) p = 0 := embed_injective (h.trans (map_zero embed).symm)
  apply HalfFock.ext
  intro y
  have he := congrArg (fun q : P => q.val ((Real.sqrt (t:ℝ))⁻¹ • y)) hp
  change (rescale _ p).val _ = (0:ℂ) at he
  rw [rescale_val,smul_inv_smul₀ hx] at he
  exact he

theorem moment_zero (p : P) : moment 0 p = HalfFock.origin p := by
  have h : rescale 0 p = lit (HalfFock.origin p) := by
    apply HalfFock.ext
    intro f
    rw [rescale_val,zero_smul]
    rfl
  rw [moment_apply,h,expect_lit]

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Tests u Λ →ₗ[ℂ] E)

/-- Mean of the variance measure. -/
def variance : ℝ := Moments.variance (residual J)

theorem variance_mean {μ : Measure ℝ≥0} {h : Moments.HasMoments μ}
    (e : Moments.mixture h = residual J) :
    variance J = ∫ t : ℝ≥0, (t : ℝ) ∂μ := by
  rw [variance,← e,Moments.variance_mixture]

variable (hd : SpatialSym s J) (hn : NormalSym s J) (hu : ‖J (start _)‖ = 1)
include hd hn hu

theorem variance_nonneg : 0 ≤ variance J :=
  (Moments.rigidity (residual_invariant s J hd) (residual_positive s J hd hn)
    (residual_one J hu)).1

theorem transition (N M : R) :
    ⟪J (normalOp s N (start _)),J (normalOp s M (start _))⟫_ℂ =
      (variance J : ℂ) * B N M := by
  obtain ⟨μ,h,_,he⟩ := distribution s J hd hn hu
  rw [gram s J hd hn,normal_image,normal_image,reduce_unit,mul_one,mul_one,
    adj_field,← he,Moments.mixture_apply,variance_mean J he]
  have hc (t : ℝ≥0) : moment (Real.sqrt (t:ℝ)) (HalfFock.field N*HalfFock.field M) =
      ((t:ℝ) : ℂ) * B N M := by
    rw [moment_pair,← Complex.ofReal_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
  simp only [hc,integral_mul_const,integral_complex_ofReal]

theorem variance_response :
    variance J = ‖J (normalOp s 1 (start _))‖^2 := by
  have e := transition s J hd hn hu 1 1
  rw [unit_B,mul_one,inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e.symm

theorem minimal_of_active (hv : variance J ≠ 0) :
    LinearMap.ker J = lowIdeal (effective u Λ) := by
  rw [← ideal_kernel s]
  refine le_antisymm ?_ ((drops_iff s J).mp (mandatory s J hd))
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  obtain ⟨μ,h,_,he⟩ := distribution s J hd hn hu
  have hi := gram s J hd hn p p
  rw [hp,inner_zero_left,← he,Moments.mixture_apply] at hi
  simp only [moment_sq,integral_complex_ofReal] at hi
  have hz : (∫ t : ℝ≥0, ‖fibre (reduce s p) t‖^2 ∂μ) = 0 :=
    Complex.ofReal_eq_zero.mp hi.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (norm_integrable h (reduce s p))).mp hz
  by_contra hne
  apply hv
  rw [variance_mean J he]
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with t ht
  have hzero : t = 0 := by
    by_contra hnt
    exact hne (fibre_faithful _ hnt (norm_eq_zero.mp (sq_eq_zero_iff.mp ht)))
  rw [hzero]
  rfl

theorem origin_of_zero (hv : variance J = 0) : residual J = HalfFock.origin := by
  obtain ⟨μ,h,hμ,he⟩ := distribution s J hd hn hu
  letI := hμ
  have h1 : Integrable (fun t : ℝ≥0 => (t:ℝ)) μ := by simpa using h 1
  rw [variance_mean J he] at hv
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => NNReal.coe_nonneg t) h1).mp hv
  apply LinearMap.ext
  intro p
  rw [← he,Moments.mixture_apply]
  calc
    _ = ∫ _t : ℝ≥0, HalfFock.origin p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with t ht
      rw [show (t:ℝ) = 0 from ht,Real.sqrt_zero,moment_zero]
    _ = _ := by rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem gram_of_zero (hv : variance J = 0) (p q : Tests u Λ) :
    ⟪J p,J q⟫_ℂ = conj (Dual.point s p) * Dual.point s q := by
  rw [gram s J hd hn,origin_of_zero s J hd hn hu hv,origin_mul,origin_adj]
  rfl

theorem point_kernel (hv : variance J = 0) :
    LinearMap.ker J = LinearMap.ker (Dual.point s) := by
  apply Submodule.ext
  intro p
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← inner_self_eq_zero (𝕜 := ℂ),
    gram_of_zero s J hd hn hu hv,mul_eq_zero]
  simp

theorem rank_one (hv : variance J = 0) (p : Tests u Λ) :
    J p = Dual.point s p • J (start _) := by
  have hm : p + (-Dual.point s p) • start _ ∈ LinearMap.ker (Dual.point s) := by
    rw [LinearMap.mem_ker,map_add,map_smul,Dual.point_one,smul_eq_mul,mul_one,add_neg_cancel]
  rw [← point_kernel s J hd hn hu hv,LinearMap.mem_ker,map_add,map_smul,neg_smul,
    ← sub_eq_add_neg,sub_eq_zero] at hm
  exact hm

theorem kernel_dichotomy :
    (0 < variance J ∧ LinearMap.ker J = lowIdeal (effective u Λ)) ∨
    (variance J = 0 ∧ LinearMap.ker J = LinearMap.ker (Dual.point s) ∧
      ∀ p, J p = Dual.point s p • J (start _)) := by
  rcases (variance_nonneg s J hd hn hu).eq_or_lt with he | he
  · exact .inr ⟨he.symm,point_kernel s J hd hn hu he.symm,rank_one s J hd hn hu he.symm⟩
  exact .inl ⟨he,minimal_of_active s J hd hn hu he.ne'⟩

theorem minimal_iff : LinearMap.ker J = lowIdeal (effective u Λ) ↔ 0 < variance J := by
  refine ⟨fun he => ?_,fun hv => minimal_of_active s J hd hn hu hv.ne'⟩
  apply lt_of_le_of_ne (variance_nonneg s J hd hn hu)
  intro hz
  have hm : normalOp s 1 (start _) ∈ LinearMap.ker J := by
    rw [LinearMap.mem_ker,← norm_eq_zero,← sq_eq_zero_iff,← variance_response s J hd hn hu,hz]
  rw [he,← minimal_kernel s,LinearMap.mem_ker] at hm
  exact response_nonzero s one_ne_zero hm

#print axioms transition
#print axioms variance_response
#print axioms kernel_dichotomy
#print axioms minimal_iff
end ADM.Quantum.Half.Classification
