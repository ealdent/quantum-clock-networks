import ClockFlow.Quarter

/-! Any finite uniform ratio bound at one pair of steps already
gives inclusion of the two translated real subspaces. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

variable {J : E → E}

def region (Γ : E → E → Prop) (J : E → E) := {x | ∃ y, Γ x y ∧ J y = y}

structure Ray (Γ : E → E → Prop) (J : E → E) (A : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E)
    extends Side Γ A U where
  herm : Herm A
  injective : Function.Injective A
  real : ∀ x, J (A x) = A (J x)

def Fits (Γ : E → E → Prop) (J : E → E) (U V : E ≃ₗᵢ[ℂ] E) :=
  ∀ x ∈ region Γ J, ∃ z ∈ region Γ J, U (V x)=V (U z)

theorem finite [CompleteSpace E] (a : Ray Γ J A U) (b : Ray Γ J B V) (d : SelfDual Γ)
    (k : ∀ w, ‖B (A w)‖ ≤ c*‖A (B w)‖) : Fits Γ J U V := by
  rintro x ⟨y,g,h⟩
  obtain ⟨z,w⟩ := image (T := A.comp B) (R := B.comp A)
    (a.injective.comp b.injective) k y
  have t := transport a.toSide b.toSide a.herm d g w
  have e := equal a.herm b.herm w
  have q : J z=z := by
    apply a.injective
    apply b.injective
    rw [← a.real,← b.real,e,a.real,b.real,h]
  exact ⟨_,⟨z,t,q⟩,by rw [compare,U.apply_symm_apply,V.apply_symm_apply]⟩

theorem unbounded [CompleteSpace E] (a : Ray Γ J A U) (b : Ray Γ J B V)
    (d : SelfDual Γ) (m : ¬ Fits Γ J U V) (r : ℝ) :
    ∃ w, ‖w‖ = 1 ∧ 0 < ‖A (B w)‖ ∧ r*‖A (B w)‖ < ‖B (A w)‖ := by
  have k : ¬ ∀ w, ‖B (A w)‖ ≤ r*‖A (B w)‖ := fun h => m (finite a b d h)
  push_neg at k
  obtain ⟨w,g⟩ := k
  have t : w ≠ 0 := by rintro rfl; simp at g
  have p := norm_pos_iff.mpr t
  have q := (a.injective.comp b.injective).ne t
  simp only [Function.comp_apply,map_zero] at q
  refine ⟨(‖w‖⁻¹:ℝ) • w,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  · simp only [ContinuousLinearMap.map_smul_of_tower,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    exact mul_pos (inv_pos.mpr p) (norm_pos_iff.mpr q)
  simp only [ContinuousLinearMap.map_smul_of_tower,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left g (inv_pos.mpr p)

end ClockFlow.Ratio
