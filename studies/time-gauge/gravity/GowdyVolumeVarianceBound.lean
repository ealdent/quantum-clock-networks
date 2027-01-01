import GowdyVolumeVarianceProjection

/-! # Variance estimate for commuting site projections

An orthogonal projection lowers the squared norm by the squared
distance from its range. Successively projecting onto commuting
ranges never increases the distance from any remaining range. -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} {P : E →L[ℂ] E}

theorem projection_error (hs : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x) (x : E) :
    ‖x - P x‖^2 = ‖x‖^2 - ‖P x‖^2 := by
  have he : ⟪P x,P x⟫_ℂ = ⟪x,P (P x)⟫_ℂ := hs.isSymmetric x (P x)
  rw [hi] at he
  rw [norm_sub_sq (𝕜 := ℂ),← he,inner_self_eq_norm_sq]
  ring

theorem projection_contract (hs : IsSelfAdjoint P) (hi : ∀ x, P (P x) = P x) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact sub_nonneg.mp ((sq_nonneg _).trans_eq (projection_error hs hi x))

variable (F : ι → E →L[ℂ] E)
  (hs : ∀ i, IsSelfAdjoint (F i)) (hi : ∀ i x, F i (F i x) = F i x)
  (hc : ∀ i j, Commute (F i) (F j)) {v : E} (hv : ∀ i, F i v = v)

include hs hi hc hv in
theorem successive (x : E) (S : Finset ι) :
    ∃ y : E, (∀ i ∈ S, F i y = y) ∧ ⟪v,y⟫_ℂ = ⟪v,x⟫_ℂ ∧
      (∀ j, ‖y - F j y‖ ≤ ‖x - F j x‖) ∧
      ‖x‖^2 - ‖y‖^2 ≤ ∑ i ∈ S, ‖x - F i x‖^2 := by
  classical
  have he (i j : ι) (y : E) : F i (F j y) = F j (F i y) :=
    DFunLike.congr_fun (hc i j).eq y
  induction S using Finset.induction_on with
  | empty => exact ⟨x,by simp, rfl,fun _ => le_rfl,by simp⟩
  | @insert i S hS ih =>
    obtain ⟨y,hy,hv',he',hgap⟩ := ih
    refine ⟨F i y,?_,?_,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hi _ _
      rw [he,hy j h]
    · have h : ⟪F i v,y⟫_ℂ = ⟪v,F i y⟫_ℂ := (hs i).isSymmetric v y
      rw [← h,hv,hv']
    · intro j
      rw [he j i,← map_sub]
      exact (projection_contract (hs i) (hi i) _).trans (he' j)
    rw [Finset.sum_insert hS]
    have e := pow_le_pow_left₀ (norm_nonneg _) (he' i) 2
    rw [projection_error (hs i) (hi i)] at e
    linarith only [hgap,e]

variable [Fintype ι]
  (hu : ‖v‖ = 1) (hr : ∀ y : E, (∀ i, F i y = y) → ∃ a : ℂ, y = a • v)

include hs hi hc hv hu hr in
theorem poincare (x : E) :
    ‖x - ⟪v,x⟫_ℂ • v‖^2 ≤ ∑ i, ‖x - F i x‖^2 := by
  let z := x - ⟪v,x⟫_ℂ • v
  have hunit : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; simp
  have hz : ⟪v,z⟫_ℂ = 0 := by
    unfold z
    rw [inner_sub_right,inner_smul_right,hunit,mul_one,sub_self]
  obtain ⟨y,hy,he,_,hgap⟩ := successive F hs hi hc hv z Finset.univ
  obtain ⟨a,ha⟩ := hr y (fun i => hy i (Finset.mem_univ i))
  rw [ha,inner_smul_right,hunit,mul_one,hz] at he
  have hzero : y = 0 := by rw [ha,he,zero_smul]
  have hsub (i : ι) : z - F i z = x - F i x := by
    unfold z
    rw [map_sub,map_smul,hv]
    abel
  rw [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hgap
  simp_rw [hsub] at hgap
  exact hgap

include hs hi hc hv hu hr in
theorem vector_bound (A : E →L[ℂ] E) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤ ∑ i, ‖(F i * A - A * F i) v‖^2 := by
  refine (poincare F hs hi hc hv hu hr (A v)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,hv,norm_sub_rev]

include hs hi hc hv hu hr in
theorem operator_bound (A : E →L[ℂ] E) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤ ∑ i, ‖F i * A - A * F i‖^2 := by
  refine (vector_bound F hs hi hc hv hu hr A).trans ?_
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa only [hu,mul_one] using (F i * A - A * F i).le_opNorm v

end Hilbert

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem Q_le (δ η : ℝ) (i : ZMod N) : ‖Q N m δ η i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact projection_contract (Q_sa δ η i) (Q_idem δ η i) x

#print axioms projection_error
#print axioms projection_contract
#print axioms successive
#print axioms poincare
#print axioms vector_bound
#print axioms operator_bound
#print axioms Q_le

end ADM.Gowdy.VolumeVariance
