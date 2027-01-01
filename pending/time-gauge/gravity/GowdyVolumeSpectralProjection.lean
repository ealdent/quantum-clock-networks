import GowdyVolumeSpectralBase

/-! # Projection order follows from the scalar norm order

The order is tested on the complement of the larger projection and
on the range of the smaller projection. The resulting identities give
both orders of multiplication. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Projection (A : E →L[ℂ] E) : Prop where
  self : IsSelfAdjoint A
  idem : ∀ x, A (A x) = A x

namespace Projection

variable {A B : E →L[ℂ] E}

theorem symmetric (h : Projection A) (x y : E) : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ :=
  h.self.isSymmetric x y

theorem residual (h : Projection A) (x : E) :
    ‖x - A x‖^2 = ‖x‖^2 - ‖A x‖^2 := by
  have he : ⟪x,A x⟫_ℂ = ⟪A x,A x⟫_ℂ := by rw [h.symmetric,h.idem]
  rw [norm_sub_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq]
  ring

theorem contraction (h : Projection A) (x : E) : ‖A x‖ ≤ ‖x‖ := by
  have he := h.residual x
  nlinarith [sq_nonneg ‖x - A x‖,norm_nonneg x]

theorem fixed (h : Projection A) {x : E} (he : ‖x‖^2 ≤ ‖A x‖^2) : A x = x := by
  have hz : ‖x - A x‖^2 = 0 :=
    le_antisymm ((h.residual x).trans_le (sub_nonpos.mpr he)) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

theorem nested (ha : Projection A) (hb : Projection B)
    (hle : ∀ x, ‖A x‖^2 ≤ ‖B x‖^2) (x : E) :
    A (B x) = A x ∧ B (A x) = A x := by
  have he := hle (x - B x)
  rw [map_sub B,hb.idem,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  rw [map_sub] at hz
  refine ⟨(sub_eq_zero.mp hz).symm,hb.fixed ?_⟩
  simpa only [ha.idem] using hle (A x)

theorem difference (ha : Projection A) (hb : Projection B)
    (hle : ∀ x, ‖A x‖^2 ≤ ‖B x‖^2) :
    Projection (B-A) ∧ ∀ x, ‖(B-A) x‖^2 = ‖B x‖^2 - ‖A x‖^2 := by
  refine ⟨⟨hb.self.sub ha.self,?_⟩,?_⟩
  · intro x
    obtain ⟨h₁,h₂⟩ := ha.nested hb hle x
    simp only [ContinuousLinearMap.sub_apply,map_sub,hb.idem,ha.idem,h₁,h₂,sub_self,sub_zero]
  intro x
  simpa only [ContinuousLinearMap.sub_apply,(ha.nested hb hle x).1] using ha.residual (B x)

theorem compl (h : Projection A) : Projection (ContinuousLinearMap.id ℂ E - A) := by
  refine ⟨(show IsSelfAdjoint (ContinuousLinearMap.id ℂ E) from IsSelfAdjoint.one (E →L[ℂ] E)).sub h.self,?_⟩
  intro x
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,h.idem,sub_self,sub_zero]

theorem disjoint_sum (ha : Projection A) (hb : Projection B)
    (hab : ∀ x, A (B x) = 0) (hba : ∀ x, B (A x) = 0) :
    Projection (A+B) ∧ ∀ x, ‖(A+B) x‖^2 = ‖A x‖^2 + ‖B x‖^2 := by
  refine ⟨⟨ha.self.add hb.self,?_⟩,?_⟩
  · intro x
    simp only [ContinuousLinearMap.add_apply,map_add,ha.idem,hb.idem,hab,hba,add_zero,zero_add]
  intro x
  rw [ContinuousLinearMap.add_apply,norm_add_sq (𝕜 := ℂ),ha.symmetric,hab,inner_zero_right]
  simp

end Projection

namespace Family

variable (F : Family E) {s t : ℝ}

theorem projection (t : ℝ) : Projection (F.P t) := ⟨F.self t,F.idem t⟩

theorem nested (hst : s ≤ t) (x : E) :
    F.P s (F.P t x) = F.P s x ∧ F.P t (F.P s x) = F.P s x :=
  (F.projection s).nested (F.projection t) (fun y => F.mono y hst) x

theorem mul_apply (s t : ℝ) (x : E) : F.P s (F.P t x) = F.P (min s t) x := by
  rcases le_total s t with h|h
  · rw [min_eq_left h,(F.nested h x).1]
  rw [min_eq_right h,(F.nested h x).2]

theorem difference (hst : s ≤ t) :
    Projection (F.P t - F.P s) ∧ ∀ x, ‖(F.P t - F.P s) x‖^2 = ‖F.P t x‖^2 - ‖F.P s x‖^2 :=
  (F.projection s).difference (F.projection t) fun y => F.mono y hst

end Family

#print axioms Projection
#print axioms Projection.self
#print axioms Projection.idem
#print axioms Projection.symmetric
#print axioms Projection.residual
#print axioms Projection.contraction
#print axioms Projection.fixed
#print axioms Projection.nested
#print axioms Projection.difference
#print axioms Projection.compl
#print axioms Projection.disjoint_sum
#print axioms Family.projection
#print axioms Family.nested
#print axioms Family.mul_apply
#print axioms Family.difference

end ADM.Gowdy.VolumeSpectral
