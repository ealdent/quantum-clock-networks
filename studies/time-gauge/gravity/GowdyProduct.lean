import GowdyProductContinuity
import GowdyProductNecessary

/-! # Countable tensor products with a chosen unit reference

The strong limit uses a phase convention. Existence of a unitary inducing
all one-site conjugations has a phase-independent criterion. -/
noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem implement_implements (h : Vacuum H) (U : ℕ → Op H) (hu : Restricted h U) :
    Implements h U (implement h U hu) :=
  implement_site h U hu

private def phaseOp (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (z : ℂ) (hz : ‖z‖ = 1) : Op H where
  toFun x := z • x
  invFun x := z⁻¹ • x
  left_inv x := inv_smul_smul₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) x
  right_inv x := smul_inv_smul₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) x
  map_add' x y := smul_add z x y
  map_smul' c x := smul_comm z c x
  norm_map' x := by change ‖z • x‖ = ‖x‖; rw [norm_smul,hz,one_mul]

private theorem phase_exists (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  · refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem implementable_iff (h : Vacuum H) (U : ℕ → Op H) :
    (∃ R : Op (Space h), Implements h U R) ↔ Summable (absDeficit h U) := by
  constructor
  · rintro ⟨R,hr⟩
    exact hr.necessary
  intro hs
  choose u hu heq using fun i => phase_exists ⟪h.val,U i h.val⟫_ℂ
  let V := fun i => (U i).trans (phaseOp H (u i) (hu i))
  have he (i : ℕ) (x : H) : V i x = u i • U i x := rfl
  have hv : Restricted h V := by
    refine Restricted.of_overlap (fun i => ‖⟪U i h.val,h.val⟫_ℂ‖) ?_ (fun _ => norm_nonneg _) hs
    intro i
    rw [he,inner_smul_right,heq,norm_inner_symm]
  refine ⟨implement h V hv, fun i W W' hw x => implement_site h V hv i W W' ?_ x⟩
  intro y
  rw [he,hw,he,map_smul]

theorem implementable_iff_real (h : Vacuum H) (U : ℕ → Op H) (a : ℕ → ℝ)
    (he : ∀ i, ⟪h.val,U i h.val⟫_ℂ = (a i : ℂ)) (hn : ∀ i, 0 ≤ a i) :
    (∃ R : Op (Space h), Implements h U R) ↔ Summable (fun i => 1 - a i) := by
  have e : absDeficit h U = (fun i => 1 - a i) := by
    funext i
    rw [absDeficit,norm_inner_symm,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i)]
  rw [implementable_iff,e]

#print axioms implement_implements
#print axioms implementable_iff
#print axioms implementable_iff_real
end ADM.Gowdy.Product
