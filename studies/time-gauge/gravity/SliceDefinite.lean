import SliceHardyBlockBase

/-! # Strict positivity of finite matrices of real multiplication operators -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Matrix Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ι : Type} [Fintype ι]

private theorem split_real (a : Matrix ι ι ℝ) (z : ι → ℂ) :
    (∑ i, ∑ j, (⟪z i,(a i j:ℂ) * z j⟫_ℂ).re) =
      (fun i => (z i).re) ⬝ᵥ (a *ᵥ fun j => (z j).re) +
      (fun i => (z i).im) ⬝ᵥ (a *ᵥ fun j => (z j).im) := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply',Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

private theorem point_test (a : Matrix ι ι ℝ)
    (hp : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (a *ᵥ x)) (z : ι → ℂ) :
    let q := ∑ i, ∑ j, (⟪z i,(a i j:ℂ) * z j⟫_ℂ).re
    0 ≤ q ∧ (q = 0 → z = 0) := by
  have h (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (a *ᵥ x) := by
    by_cases hx : x = 0
    · rw [hx,zero_dotProduct]
    exact (hp x hx).le
  dsimp only
  rw [split_real]
  let v := fun i => (z i).re
  let w := fun i => (z i).im
  refine ⟨add_nonneg (h v) (h w),fun he => ?_⟩
  have hv : v = 0 := by
    by_contra hv
    exact (add_pos_of_pos_of_nonneg (hp v hv) (h w)).ne' he
  have hw : w = 0 := by
    by_contra hw
    exact (add_pos_of_nonneg_of_pos (h v) (hp w hw)).ne' he
  funext i
  exact Complex.ext (congrFun hv i) (congrFun hw i)

variable (A : Matrix ι ι (Op H)) (a : ℝ → Matrix ι ι ℝ)
  (ha : ∀ i j ψ, ⇑(A i j ψ) =ᵐ[volume] fun r => (a r i j : ℂ) * ψ r)

private def formDensity (z : ι → H) (r : ℝ) : ℝ :=
  ∑ i, ∑ j, (⟪z i r,A i j (z j) r⟫_ℂ).re

private theorem form_integral (z : ι → H) :
    Integrable (formDensity A z) volume ∧
    (∫ r, formDensity A z r) = ∑ i, (⟪z i, ∑ j, A i j (z j)⟫_ℂ).re := by
  have h (i j : ι) : Integrable (fun r => (⟪z i r,A i j (z j) r⟫_ℂ).re) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (z i) (A i j (z j))).re
  have hr (i : ι) := integrable_finset_sum Finset.univ (fun j _ => h i j)
  refine ⟨integrable_finset_sum _ (fun i _ => hr i),?_⟩
  unfold formDensity
  rw [integral_finset_sum _ (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j),inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (z i) (A i j (z j)))).trans
    (congrArg Complex.re (L2.inner_def (z i) (A i j (z j))).symm)

include ha in
/-- The real matrices need only be positive definite almost everywhere.
Integrability follows from the operator action itself. -/
theorem real_block_positive_ae
    (hp : ∀ᵐ r ∂volume, ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (a r *ᵥ x))
    (z : ι → H) (hz : z ≠ 0) :
    0 < ∑ i, (⟪z i, ∑ j, A i j (z j)⟫_ℂ).re := by
  have hf : ∀ᵐ r ∂volume, ∀ i j, A i j (z j) r = (a r i j : ℂ) * z j r :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ha i j (z j)
  have hq : ∀ᵐ r ∂volume, 0 ≤ formDensity A z r ∧
      (formDensity A z r = 0 → (fun i => z i r) = 0) := by
    filter_upwards [hf,hp] with r he hr
    simp only [formDensity,he]
    exact point_test (a r) hr (fun i => z i r)
  obtain ⟨hi,he⟩ := form_integral A z
  have hn : 0 ≤ᵐ[volume] formDensity A z := hq.mono fun _ h => h.1
  rw [← he]
  refine (integral_nonneg_of_ae hn).lt_of_ne fun h => hz ?_
  have hw := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  funext i
  apply Lp.ext
  filter_upwards [hw,hq,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hk h0
  exact (congrFun (hk.2 hr) i).trans h0.symm

include ha in
theorem definite_of_real (hp : ∀ r, ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (a r *ᵥ x)) :
    Definite A := by
  intro z he
  by_contra hn
  exact (real_block_positive_ae A a ha (ae_of_all _ hp) z hn).ne' he

#print axioms real_block_positive_ae
#print axioms definite_of_real

end ADM.Slice.Hardy
