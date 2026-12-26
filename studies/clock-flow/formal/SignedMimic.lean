import ClockFlow.FiniteMimic

/-! Compress the inverse separately on each spectral half. Finite
experiments with non-real offsets have exact finite realizations,
even with very different scales on the two halves. -/
noncomputable section
namespace ClockFlow.SignedMimic
open Module Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : End ℂ E} {m : ℝ}

structure Half (K : End ℂ E) (m : ℝ) : Prop where
  symm : K.IsSymmetric
  definite : ∀ u, u ≠ 0 → (inner ℂ u (K u)).re ≠ 0
  cap : ∀ u, |(inner ℂ u (K u)).re| ≤ m*‖u‖^2

def response (K : End ℂ E) (z : ℂ) (x y : E) := y-z • K y = K x

theorem Half.inject (h : Half K m) : Function.Injective K := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u k
  by_contra n
  exact h.definite u n (by rw [k,inner_zero_right]; rfl)

theorem Half.offset (h : Half K m) {z : ℂ} (p : z.im ≠ 0) :
    Function.Injective (1-z • K : End ℂ E) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u k
  change u-z • K u = 0 at k
  by_contra n
  have e := congrArg (fun w => (inner ℂ u w).im) (sub_eq_zero.mp k)
  have j : (inner ℂ u (K u)).im = 0 := h.symm.im_inner_self_apply u
  dsimp only at e
  rw [inner_smul_right,Complex.mul_im,j,mul_zero,zero_add,inner_self_eq_norm_sq_to_K] at e
  have a : ((‖u‖:ℂ)^2).im = 0 := by rw [← Complex.ofReal_pow,Complex.ofReal_im]
  exact (mul_ne_zero p (h.definite u n)) (e.symm.trans a)

variable (S : Submodule ℂ E) [FiniteDimensional ℂ S]

def shrink (S : Submodule ℂ E) [FiniteDimensional ℂ S] (K : End ℂ E) : End ℂ S :=
  S.orthogonalProjection.toLinearMap.comp (K.comp S.subtype)

theorem Half.inherit (h : Half K m) : Half (shrink S K) m := by
  change Half (S.orthogonalProjection.toLinearMap.comp (K.comp S.subtype)) m
  constructor
  · intro u v
    change inner ℂ (S.orthogonalProjection (K u)) v = inner ℂ u (S.orthogonalProjection (K v))
    rw [inner_orthogonalProjection_eq_of_mem_left,inner_orthogonalProjection_eq_of_mem_right,h.symm]
  · intro u ne
    change (inner ℂ u (S.orthogonalProjection (K u))).re ≠ 0
    rw [inner_orthogonalProjection_eq_of_mem_left]
    exact h.definite u (fun k => ne (Subtype.ext k))
  · intro u
    change |(inner ℂ u (S.orthogonalProjection (K u))).re| ≤ _
    rw [inner_orthogonalProjection_eq_of_mem_left]
    exact h.cap u

theorem preserve (x y : S) (z : ℂ) (e : response K z (x:E) y) :
    response (shrink S K) z x y := by
  have h := congrArg S.orthogonalProjection e
  rw [map_sub,map_smul,orthogonalProjection_mem_subspace_eq_self] at h
  exact h

theorem finite_half [Fintype ι] (h : Half K m) (v : ι → E) :
    ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧ finrank ℂ S ≤ Fintype.card ι ∧
      ∃ (F : End ℂ S) (x : ι → S), Half F m ∧ Function.Bijective F ∧
        (∀ i, (x i:E) = v i) ∧
        (∀ i j, inner ℂ (x i) (x j) = inner ℂ (v i) (v j)) ∧
        (∀ i (z : ℂ), K (v i) = z • v i → F (x i) = z • x i) ∧
        (∀ i j z, z.im ≠ 0 → response K z (v i) (v j) →
          ∀ y, response F z (x i) y ↔ y = x j) := by
  let S := span ℂ (Set.range v)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let x := fun i => (⟨v i,subset_span (Set.mem_range_self i)⟩ : S)
  have q := h.inherit S
  refine ⟨S,inferInstance,finrank_range_le_card v,shrink S K,x,q,
    ⟨q.inject,LinearMap.injective_iff_surjective.mp q.inject⟩,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i z e
    change S.orthogonalProjection (K (v i)) = _
    rw [e,map_smul]
    exact congrArg (fun y : S => z • y) (orthogonalProjection_mem_subspace_eq_self (x i))
  intro i j z p e y
  have k := preserve S (x i) (x j) z e
  exact ⟨fun r => q.offset p ((show _ = shrink S K (x i) from r).trans k.symm),
    fun r => r.symm ▸ k⟩

end ClockFlow.SignedMimic
