import SliceAdmissibleTorus

/-! # Embedded equivariant surfaces and quantitative perturbation stability -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

/-- A uniform lower distance bound on the covering space. -/
def Lower (A : Surface) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y, c * ‖x-y‖ ≤ ‖A x - A y‖

def EU {Ω : Type} (F : Ω → Frame) (δ : Deck) : Set Surface :=
  {A | A ∈ U F δ ∧ Lower A}

theorem Lower.anti (hl : Lower A) : ∃ K : ℝ≥0, AntilipschitzWith K A := by
  obtain ⟨c,hc,ha⟩ := hl
  refine ⟨⟨c⁻¹,by positivity⟩,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (le_inv_mul_iff₀ hc).mpr (ha x y)

theorem Lower.injective (hl : Lower A) : Function.Injective A := by
  obtain ⟨_,h⟩ := hl.anti
  exact h.injective

theorem EU.lipschitz (ha : A ∈ EU F δ) : ∃ K : ℝ≥0, LipschitzWith K A := by
  have hd := (contDiff_infty_iff_fderiv.mp ha.1.1).2.continuous
  obtain ⟨K,hK⟩ := (show IsCompact slopeBox from isCompact_Icc).exists_bound_of_continuousOn
    hd.continuousOn
  have he : ∀ x, ‖fderiv ℝ A x‖ ≤ K := by
    refine of_box (P:=fun p => ‖fderiv ℝ A p‖ ≤ K) ?_ hK
    intro i p
    have hv : fderiv ℝ A (p + step i) = fderiv ℝ A p :=
      (congrArg Prod.snd (ha.1.2.1.jet_shift i p)).trans (add_zero _)
    exact congrArg (fun L : J => ‖L‖ ≤ K) hv
  exact ⟨⟨K,(norm_nonneg _).trans (he 0)⟩,lipschitzWith_of_nnnorm_fderiv_le
    (ha.1.1.differentiable (by simp)) (fun x => he x)⟩

/-- On the cover the map is bi-Lipschitz onto a closed subset. -/
theorem EU.closedEmbedding (ha : A ∈ EU F δ) : Topology.IsClosedEmbedding A := by
  obtain ⟨_,hl⟩ := ha.2.anti
  obtain ⟨_,hu⟩ := EU.lipschitz ha
  exact hl.isClosedEmbedding hu.uniformContinuous

theorem lower_add_estimate {c K : ℝ} (hl : ∀ x y, c * ‖x-y‖ ≤ ‖A x - A y‖)
    (hb : ContDiff ℝ ∞ B) (hd : ∀ x, ‖fderiv ℝ B x‖ ≤ K) (x y : X) :
    (c - K) * ‖x-y‖ ≤ ‖(A+B) x - (A+B) y‖ := by
  have he := (convex_univ (𝕜:=ℝ) (E:=X)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hb.differentiable (by simp) p) (fun p _ => hd p) (mem_univ y) (mem_univ x)
  have h := norm_sub_le ((A+B) x - (A+B) y) (B x - B y)
  have eq : (A+B) x - (A+B) y - (B x - B y) = A x - A y := by
    simp only [Pi.add_apply]
    abel
  rw [eq] at h
  rw [sub_mul]
  linarith only [h,he,hl x y]

theorem lower_add {c K : ℝ} (hl : ∀ x y, c * ‖x-y‖ ≤ ‖A x - A y‖)
    (hb : ContDiff ℝ ∞ B) (hd : ∀ x, ‖fderiv ℝ B x‖ ≤ K) (hk : K < c) : Lower (A+B) :=
  ⟨c-K,sub_pos.mpr hk,lower_add_estimate hl hb hd⟩

#print axioms Lower.injective
#print axioms EU.lipschitz
#print axioms EU.closedEmbedding
#print axioms lower_add
end ADM.Slice.LocalAction.Torus
