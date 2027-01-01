import TorusSharpDomainBase

/-! # The deficiency criterion in the ordinary product of physical Hilbert spaces -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

private def closedCore (A : Op D) : Submodule ℂ (↥neutral × ↥neutral) :=
  (LinearMap.range (j.prod (j.comp A))).topologicalClosure

private theorem shifted_norm {A : Op D} (hs : NormalField.Sym j A) {x y : ↥neutral}
    (h : (x,y) ∈ closedCore A) :
    ‖y - Complex.I • x‖^2 = ‖y‖^2 + ‖x‖^2 := by
  have hc : IsClosed {p : ↥neutral × ↥neutral | ⟪p.2,p.1⟫_ℂ = ⟪p.1,p.2⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_fst) (continuous_fst.inner continuous_snd)
  have he : ⟪y,x⟫_ℂ = ⟪x,y⟫_ℂ :=
    closure_minimal (s := Set.range fun z : D => (j z,j (A z)))
      (by rintro _ ⟨z,rfl⟩; exact hs z z) hc h
  have him : (⟪y,x⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im,inner_conj_symm,he]
  have hz : RCLike.re (Complex.I * ⟪y,x⟫_ℂ) = 0 := by
    change (Complex.I * ⟪y,x⟫_ℂ).re = 0
    rw [Complex.mul_re,Complex.I_re,Complex.I_im,him]
    ring
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,hz,norm_smul,Complex.norm_I,one_mul,
    mul_zero,sub_zero]

private def shift (A : Op D) : ↥(closedCore A) →L[ℂ] ↥neutral :=
  ((ContinuousLinearMap.snd ℂ ↥neutral ↥neutral) -
    Complex.I • ContinuousLinearMap.fst ℂ ↥neutral ↥neutral).comp (closedCore A).subtypeL

/-- The graph norm controls both components, so the shifted image of the
closed graph is closed. The negative deficiency equation makes it dense. -/
private theorem shift_onto {A : Op D} (hs : NormalField.Sym j A)
    (hneg : ∀ x : ↥neutral, (∀ z : D, ⟪j (A z),x⟫_ℂ = -Complex.I * ⟪j z,x⟫_ℂ) → x = 0) :
    Function.Surjective (shift A) := by
  let K := LinearMap.range (shift A).toLinearMap
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply hneg
    intro z
    have hz : (j z,j (A z)) ∈ closedCore A :=
      (LinearMap.range (j.prod (j.comp A))).le_topologicalClosure ⟨z,rfl⟩
    have he := (K.mem_orthogonal x).mp hx _ ⟨⟨(j z,j (A z)),hz⟩,rfl⟩
    change ⟪j (A z) - Complex.I • j z,x⟫_ℂ = 0 at he
    rwa [inner_sub_left,inner_smul_left,Complex.conj_I,sub_eq_zero] at he
  have ha : AntilipschitzWith 1 (shift A) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    rintro ⟨⟨x,y⟩,h⟩
    change max ‖x‖ ‖y‖ ≤ 1 * ‖y - Complex.I • x‖
    rw [one_mul]
    apply max_le
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [shifted_norm hs h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [shifted_norm hs h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  haveI : CompleteSpace ↥(closedCore A) := by unfold closedCore; infer_instance
  have hc : IsClosed (K : Set ↥neutral) := ha.isClosed_range (shift A).uniformContinuous
  intro w
  change w ∈ (K : Set ↥neutral)
  rw [← hc.closure_eq,← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,
    ho,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- Vanishing of both deficiency spaces identifies the full weak graph.
The shift by +i has no residual eigenvector after solving the -i equation. -/
theorem maximal_of_no_defect {A : Op D} (hs : NormalField.Sym j A)
    (hd : ∀ a : ℂ, a.im ≠ 0 → ∀ x : ↥neutral,
      (∀ z : D, ⟪j (A z),x⟫_ℂ = a * ⟪j z,x⟫_ℂ) → x = 0) : Maximal A := by
  intro x y hw
  obtain ⟨⟨⟨u,v⟩,h⟩,he⟩ := shift_onto hs (hd (-Complex.I) (by simp)) (y - Complex.I • x)
  change v - Complex.I • u = y - Complex.I • x at he
  have hy : y - v = Complex.I • (x - u) := by
    rw [smul_sub]
    calc
      y - v = (y - Complex.I • x) - (v - Complex.I • u) +
          (Complex.I • x - Complex.I • u) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have hx : x - u = 0 := by
    apply hd Complex.I (by simp)
    intro z
    rw [inner_sub_right,hw z,weak_of_mem_closure hs h z,← inner_sub_right,hy,inner_smul_right]
  rw [hx,smul_zero] at hy
  rw [sub_eq_zero.mp hx,sub_eq_zero.mp hy]
  exact h

#print axioms maximal_of_no_defect

end ADM.Quantum.Sharp.Free
