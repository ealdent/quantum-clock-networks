import ClockFlow.TomitaNorm
import ClockFlow.SpectralCost

/-! A finite multiplicative slack automatically improves to one.
The density input is the dense range of the quarter power. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

variable [CompleteSpace E] {J : E → E}

def mismatch (U V : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℂ] E :=
  ((V.trans U).trans V.symm).trans U.symm

omit [CompleteSpace E] in
theorem keep (p : Fits Γ J U V) :
    Set.MapsTo (mismatch U V) (region Γ J) (region Γ J) := by
  intro x g
  obtain ⟨z,h,k⟩ := p x g
  change U.symm (V.symm (U (V x))) ∈ _
  rwa [k,V.symm_apply_apply,U.symm_apply_apply]

theorem price (a : Ray Γ J A U) (b : Ray Γ J B V) (s : Power Γ) (t : Tomita Γ J)
    (p : ∀ w, ‖B (A w)‖ ≤ c*‖A (B w)‖) (g : Γ x y) (w : E) :
    ‖inner ℂ y (B (A w))‖ ≤ ‖y‖*‖A (B w)‖ := by
  obtain ⟨z,m⟩ := image (T := A.comp B) (R := B.comp A)
    (a.injective.comp b.injective) p y
  have r : Γ (mismatch U V x) z := transport a.toSide b.toSide a.herm s.dual g m
  have k := interpolate s.metric t (keep (finite a b s.dual p)) g r
  have l : inner ℂ y (B (A w)) = inner ℂ z (A (B w)) := (m w).symm
  rw [l]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

theorem remove (a : Ray Γ J A U) (b : Ray Γ J B V) (s : Power Γ) (t : Tomita Γ J)
    (d : Dense {y | ∃ x, Γ x y}) (p : ∀ w, ‖B (A w)‖ ≤ c*‖A (B w)‖) (w : E) :
    ‖B (A w)‖ ≤ ‖A (B w)‖ := by
  let y := B (A w)
  have l : IsClosed {z | ‖inner ℂ z y‖ ≤ ‖z‖*‖A (B w)‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm
      (continuous_norm.mul continuous_const)
  have v : {z | ∃ x, Γ x z} ⊆ {z | ‖inner ℂ z y‖ ≤ ‖z‖*‖A (B w)‖} := by
    rintro z ⟨x,g⟩
    exact price a b s t p g w
  have h : ‖inner ℂ y y‖ ≤ ‖y‖*‖A (B w)‖ := closure_minimal v l (d y)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  change ‖y‖ ≤ _
  nlinarith [norm_nonneg y,norm_nonneg (A (B w))]

end ClockFlow.Ratio
