import SliceEndpointStateMax

/-! # Norming real characters with a positive extension to all operators -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem State.normalized {x : E} (hx : x ≠ 0) :
    State (fun V : Op E => (⟪x,V x⟫_ℂ).re / ‖x‖^2) where
  add U V := by rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,add_div]
  smul r U := by
    rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mul_div_assoc]
  one := by
    rw [ContinuousLinearMap.one_apply,
      show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  pos _ hV := div_nonneg (hV x) (sq_nonneg _)

/-- A positive state norming T and factoring through both sides of
each element of A. Completeness or norm closure of A is unnecessary. -/
theorem norming (A : Subalgebra ℝ (Op E)) (ha : ∀ U ∈ A, IsSelfAdjoint U)
    {T : Op E} (ht : T ∈ A) (hne : T ≠ 0) :
    ∃ φ : Op E →L[ℝ] ℝ, φ 1 = 1 ∧ |φ T| = ‖T‖ ∧
      (∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V) ∧
      ∀ U ∈ A, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U := by
  have hpoint : ∃ x : E, T x ≠ 0 := by
    by_contra! hf
    exact hne (ContinuousLinearMap.ext hf)
  obtain ⟨x,hx⟩ := hpoint
  have hne' : x ≠ 0 := fun he => hx (by rw [he,map_zero])
  have hs : Stable A {φ : Op E → ℝ | State φ} :=
    ⟨State.compact,⟨_,State.normalized hne'⟩,fun _ h => h,
      fun _ h W hw hz => (show State _ from h).tilted (ha W hw) hz⟩
  obtain ⟨α,hsα,hmax⟩ := hs.maximizers ha (A.mul_mem ht ht)
  obtain ⟨M,hM,hstable,hmin⟩ := hsα.minimal
  obtain ⟨φ,hφ⟩ := hstable.nonempty
  have hv (U : Op E) (hu : U ∈ A) : φ (U*U) = φ U * φ U := by
    obtain ⟨r,hr,hle⟩ := hstable.maximizers ha hu
    have he : φ U = r := (hmin _ (sep_subset _ _) hr hφ).2
    exact hstable.variance ha hu hφ (fun ψ hψ => (hle _ hψ).trans_eq he.symm)
  have h := hstable.state _ hφ
  refine ⟨h.continuousLinear,h.one,?_,h.pos,fun U hu => h.factors (ha _ hu) (hv U hu)⟩
  change |φ T| = ‖T‖
  refine le_antisymm (h.bound _) (T.opNorm_le_bound (abs_nonneg _) ?_)
  intro y
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  have hm := hmax _ (State.normalized hy)
  change (⟪y,(T*T) y⟫_ℂ).re / ‖y‖^2 ≤ α at hm
  have he : ⟪T y,T y⟫_ℂ = ⟪y,T (T y)⟫_ℂ := (ha T ht).isSymmetric _ _
  rw [ContinuousLinearMap.mul_apply,← he,
    show (⟪T y,T y⟫_ℂ).re = ‖T y‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    ← (hM hφ).2,hv T ht] at hm
  have hh := (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hy) 2)).mp hm
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rwa [mul_pow,sq_abs,pow_two (φ T)]

theorem character (A : Subalgebra ℝ (Op E)) (ha : ∀ U ∈ A, IsSelfAdjoint U)
    {T : Op E} (ht : T ∈ A) (hne : T ≠ 0) :
    ∃ φ : Op E →L[ℝ] ℝ, φ 1 = 1 ∧ φ T ≠ 0 ∧
      (∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V) ∧
      ∀ U ∈ A, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U := by
  obtain ⟨φ,h1,hn,hp,hm⟩ := norming A ha ht hne
  exact ⟨φ,h1,abs_pos.mp (hn.symm ▸ norm_pos_iff.mpr hne),hp,hm⟩

#print axioms norming
#print axioms character
end ADM.Slice.Endpoint
