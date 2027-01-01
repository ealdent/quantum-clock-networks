import SliceLocalFormScarce

/-! # Allow both local and reduced skew-form errors -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
variable {u v : E} {w : X → F} {b : F} {L d c ε η K : ℝ}

/-- A pairwise test on one input at resolution d. The second reading is at the
origin. Only a one-sided calibration of the skew-form magnitude is needed. -/
structure Match (J : E →ₗᵢ[ℂ] F) (T : X → (F →ₗᵢ[ℂ] F))
    (w : X → F) (b : F) (u v : E) (L d ε η : ℝ) : Prop where
  shift : ∀ a x, T a (w x) = w (a+x)
  outside : ∀ x, L*d < chord x 0 → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε*d
  fit :
    let P := J.toContinuousLinearMap†
    ‖⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ‖ ≤ ‖⟪P (w 0),P b⟫_ℂ - ⟪P b,P (w 0)⟫_ℂ‖ + η*d

theorem Match.of_exact (hw : ∀ a x, T a (w x) = w (a+x))
    (ho : ∀ x, L*d < chord x 0 → ⟪w x,b⟫_ℂ = ⟪b,w x⟫_ℂ)
    (hr : (J.toContinuousLinearMap†) (w 0) = u)
    (ht : (J.toContinuousLinearMap†) b = v) :
    Match J T w b u v L d 0 0 := by
  exact ⟨hw,fun x hx => by rw [ho x hx,sub_self,norm_zero,zero_mul],
    by simp only [hr,ht,zero_mul,add_zero]; exact le_rfl⟩

theorem Match.price (m : Match J T w b u v L d ε η) (q : Fixed J T)
    (hL : 0 < L) (hd : 0 < d) (hs : L*d ≤ 1/(4*π)) (hε : 0 ≤ ε)
    (hresp : c*d < ‖⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ‖)
    (hk : 2*(4*π*L)^3*K^2 + ε + η ≤ c) :
    K^2 < d*‖w 0‖ * (d*‖b‖) := by
  have h := lt_of_lt_of_le hresp (m.fit.trans
    (add_le_add_right (cubic q m.shift (mul_pos hL hd) hs (mul_nonneg hε hd.le) m.outside) _))
  by_contra! hbad
  have hq := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*(4*π*L)^3*d by positivity)
  linarith only [mul_le_mul_of_nonneg_right hk hd.le,hq,h]
#print axioms Match.of_exact
#print axioms Match.price

end LocalForm

end ADM.Slice
