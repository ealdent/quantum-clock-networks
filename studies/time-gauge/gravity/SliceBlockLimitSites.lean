import SliceBlock
import SliceConeSpanChord

/-! # Separated equal-time tests force a range condition -/
noncomputable section
namespace ADM.Slice.Block.Limit
open Pair ContinuousLinearMap
open LocalAction.Torus (chord chord_gt_iff chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U : X → F →ₗᵢ[ℂ] F} {B : X → E →L[ℂ] F} {G H : Op E} {δ : ℝ}

/-- An intermediate point antipodal to x and y in different circles. -/
theorem third (hd : δ < 1) (x y : X) : ∃ z : X, δ < chord x z ∧ δ < chord y z := by
  let z : X := fun i => if i = 0 then x 0 - π else y 1 - π
  refine ⟨z,chord_gt_iff.mpr ⟨0,?_⟩,chord_gt_iff.mpr ⟨1,?_⟩⟩
  · rw [show x 0 - z 0 = π by simp [z],Real.sin_pi_div_two,abs_one]; exact hd
  · rw [show y 1 - z 1 = π by simp [z],Real.sin_pi_div_two,abs_one]; exact hd

def EqualTime (G : Op E) (B : X → E →L[ℂ] F) (δ : ℝ) : Prop :=
  ∀ x y, δ < chord x y → ∀ v, (A G (B x)*A G (B y) - A G (B y)*A G (B x)) (J E F v) = 0

theorem range_on (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v)
    (hd : δ < 1) (x : X) (v : E)
    (he : ∀ z y, δ < chord z y →
      (A G (B z)*A G (B y) - A G (B y)*A G (B z)) (J E F v) = 0) :
    B x (G v) = 0 := by
  have h (z y : X) (hs : δ < chord z y) : B z (G v) = B y (G v) := by
    apply sub_eq_zero.mp
    have h' := congrArg (fun u : Full E F => u.ofLp.2) (he z y hs)
    simp only [sub_apply,mul_apply,A_J] at h'
    exact h'
  apply hU
  intro d
  obtain ⟨z,h₁,h₂⟩ := third hd (d+x) x
  rw [hb,h _ _ h₁,h _ _ h₂]

theorem EqualTime.range (he : EqualTime G B δ)
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v) (hd : δ < 1) (x : X) :
    B x ∘L G = 0 :=
  ContinuousLinearMap.ext fun v => range_on hU hb hd x v fun z y hs => he z y hs v

/-- Injectivity suffices without a bounded inverse or spectral gap. -/
theorem EqualTime.zero (he : EqualTime G B δ)
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v) (hd : δ < 1)
    (hg : IsSelfAdjoint G) (hi : Function.Injective G) (x : X) : B x = 0 := by
  have h := congrArg (fun C : E →L[ℂ] F => C†) (he.range hU hb hd x)
  dsimp only at h
  rw [adjoint_comp,hg.adjoint_eq,map_zero] at h
  have h' : (B x)† = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    apply hi
    rw [zero_apply,map_zero,← comp_apply,h,zero_apply]
  rw [← adjoint_adjoint (B x),h',map_zero]

theorem EqualTime.cross (he : EqualTime G B δ)
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v) (hd : δ < 1)
    (hg : IsSelfAdjoint G) (hi : Function.Injective G)
    {x : X} {C : E →L[ℂ] F}
    (hc : compress (J E F) (A G (B x)*A H C - A H C*A G (B x)) = 0) :
    Commute G H := by
  rw [comm,he.zero hU hb hd hg hi x] at hc
  exact sub_eq_zero.mp (by simpa using hc)

#print axioms third
#print axioms range_on
#print axioms EqualTime.zero
#print axioms EqualTime.cross
end ADM.Slice.Block.Limit
