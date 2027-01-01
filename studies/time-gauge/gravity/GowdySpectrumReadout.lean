import GowdySpectrumCriterion
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


theorem combine_norm (u : Modes → Sector) (x : Coeff) :
    (‖combine u x‖^2 : ℝ) = (∑ i ∈ x.support, ∑ j ∈ x.support,
      conj (x i) * x j * ⟪u i,u j⟫_ℂ).re := by
  have h : ‖combine u x‖^2 = (⟪combine u x,combine u x⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [h,combine,Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cauchy_kernel (u : Modes → Sector) (f : Sector) :
    Gram.Positive (fun i j => (↑(‖f‖^2):ℂ) * ⟪u i,u j⟫_ℂ -
      conj ⟪f,u i⟫_ℂ * ⟪f,u j⟫_ℂ) := by
  intro s c
  let z := ∑ i ∈ s, c i • u i
  have e : (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
      ((↑(‖f‖^2):ℂ) * ⟪u i,u j⟫_ℂ - conj ⟪f,u i⟫_ℂ * ⟪f,u j⟫_ℂ)) =
      (↑(‖f‖^2):ℂ) * ⟪z,z⟫_ℂ - conj ⟪f,z⟫_ℂ * ⟪f,z⟫_ℂ := by
    simp only [z,sum_inner,inner_sum,inner_smul_left,inner_smul_right,map_sum,map_mul,
      Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,sub_nonneg]
  have he : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [he,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

def readout (u v : Modes → Sector) (f : Sector) (i : Modes) := ⟪f,u i⟫_ℂ • v i

theorem readout_bound {u v : Modes → Sector}
    (e : ∀ i j, ⟪gen i,gen j⟫_ℂ = ⟪u i,u j⟫_ℂ * ⟪v i,v j⟫_ℂ) (f : Sector) (x : Coeff) :
    ‖combine (readout u v f) x‖ ≤ ‖f‖ * ‖combine gen x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,combine_norm,combine_norm]
  have h := (cauchy_kernel u f).mul v x.support x
  have hc : (∑ i ∈ x.support, ∑ j ∈ x.support, conj (x i) * x j *
      (((↑(‖f‖^2):ℂ) * ⟪u i,u j⟫_ℂ - conj ⟪f,u i⟫_ℂ * ⟪f,u j⟫_ℂ) *
        ⟪v i,v j⟫_ℂ)) =
      (↑(‖f‖^2):ℂ) * (∑ i ∈ x.support, ∑ j ∈ x.support,
         conj (x i) * x j * ⟪gen i,gen j⟫_ℂ) -
      ∑ i ∈ x.support, ∑ j ∈ x.support, conj (x i) * x j *
        ⟪readout u v f i,readout u v f j⟫_ℂ := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [e,readout,readout,inner_smul_left,inner_smul_right]
    ring
  rw [hc,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact sub_nonneg.mp h

theorem gen_dense : DenseRange (combine gen) := by
  let K := (LinearMap.range (combine gen)).topologicalClosure
  intro x
  change x ∈ K
  refine gen_induction (P := fun y => y ∈ K) x
    (Submodule.isClosed_topologicalClosure _) ?_ K.zero_mem
    (fun _ _ => K.add_mem) (fun c _ => K.smul_mem c)
  intro w
  exact Submodule.le_topologicalClosure _
    ⟨Finsupp.single w 1,by simp [combine]⟩

theorem extend_of_bound (u : Modes → Sector) (C : ℝ)
    (hb : ∀ x, ‖combine u x‖ ≤ C * ‖combine gen x‖) :
    ∃ T : Sector →L[ℂ] Sector, (∀ w, T (gen w) = u w) ∧
      ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  let a := combine gen
  let b := combine u
  let K := LinearMap.range a
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective
    a.rangeRestrict (LinearMap.range_rangeRestrict a)
  have hr' (x : K) : a (r x) = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let S : K →L[ℂ] Sector := (b.comp r).mkContinuous C fun x => by
    change ‖b (r x)‖ ≤ C * ‖(x : Sector)‖
    have h : ‖b (r x)‖ ≤ C * ‖a (r x)‖ := hb _
    rwa [hr'] at h
  have hd : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (gen_dense w)
    rintro _ ⟨x,rfl⟩
    exact ⟨a.rangeRestrict x,rfl⟩
  let L := S.extend K.subtypeL hd K.subtypeₗᵢ.isometry.isUniformInducing
  have he (x : Coeff) : L (a x) = b x := by
    change S.extend _ _ _ (K.subtypeL (a.rangeRestrict x)) = _
    rw [ContinuousLinearMap.extend_eq]
    change b (r (a.rangeRestrict x)) = b x
    have e : a (r (a.rangeRestrict x)) = a x := hr' _
    have h : ‖b (r (a.rangeRestrict x)-x)‖ ≤ C * ‖a (r (a.rangeRestrict x)-x)‖ := hb _
    rw [map_sub a,e,sub_self,norm_zero,mul_zero,norm_le_zero_iff,map_sub] at h
    exact sub_eq_zero.mp h
  refine ⟨L,fun w => ?_,fun x => ?_⟩
  · simpa only [a,b,combine,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single w 1)
  · have hc : IsClosed {x | ‖L x‖ ≤ C * ‖x‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (s := Set.range a) ?_ hc (gen_dense x)
    rintro _ ⟨x,rfl⟩
    change ‖L (a x)‖ ≤ C * ‖a x‖
    rw [he]
    exact hb x

#print axioms readout_bound
#print axioms extend_of_bound
end ADM.Gowdy.Operator.Spectrum.Regular
