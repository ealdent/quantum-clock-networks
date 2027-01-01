import SliceLocalFormCubic

/-! Inverse-square output cost of a linear response on a single physical input. -/
noncomputable section
namespace ADM.Slice.LocalForm
open Filter Set ContinuousLinearMap LocalAction.Torus
open Reduction (Fixed skewBall skew_closed skew_convex)
open scoped Topology InnerProduct InnerProductSpace Real
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1100000

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
    {w : X → F} {b : F} {y : X} {d ε : ℝ}

variable [CompleteSpace E] [CompleteSpace F] {u v : E} {L c η : ℝ}

/-- d is the positive time separation. ε and η are independent error
allowances per unit separation outside the cone and on compression. -/
theorem growth_with_error (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hL : 0 < L) (hd : 0 < d) (hs : L*d ≤ 1/(4*π)) (hε : 0 ≤ ε)
    (hout : ∀ x, L*d < chord x y → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε*d)
    (hcal : 2*(‖u - (J.toContinuousLinearMap†) (w 0)‖*‖v‖ +
      ‖(J.toContinuousLinearMap†) (w 0)‖*‖v - (J.toContinuousLinearMap†) b‖) ≤ η*d)
    (hresp : c*d ≤ ‖⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ‖) :
    ((c-ε-η)/(2*(4*π*L)^3))/d^2 ≤ ‖w 0‖*‖b‖ := by
  have h := (hresp.trans (calibration u v _ _)).trans
    (add_le_add (cubic q hw (mul_pos hL hd) hs (mul_nonneg hε hd.le) hout) hcal)
  have ht : (c-ε-η)*d ≤ 2*‖w 0‖*‖b‖*(4*π*(L*d))^3 := by linarith only [h]
  rw [div_le_iff₀ (by positivity : 0 < d^2),div_le_iff₀ (by positivity : 0 < 2*(4*π*L)^3)]
  exact (mul_le_mul_iff_left₀ hd).mp (ht.trans_eq (by ring))

/-- On exact calibration only the outside-cone error remains. -/
theorem growth (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hL : 0 < L) (hd : 0 < d) (hs : L*d ≤ 1/(4*π)) (hε : 0 ≤ ε)
    (hout : ∀ x, L*d < chord x y → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε*d)
    (hu : (J.toContinuousLinearMap†) (w 0) = u)
    (hv : (J.toContinuousLinearMap†) b = v)
    (hresp : c*d ≤ ‖⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ‖) :
    ((c-ε)/(2*(4*π*L)^3))/d^2 ≤ ‖w 0‖*‖b‖ := by
  simpa only [sub_zero] using growth_with_error (η := 0) q hw hL hd hs hε hout
    (by simp [hu,hv]) hresp

/-- A single reduced output curve and two evaluations on the enlarged
space suffice for the quantitative obstruction. -/
theorem growth_time {a : ℝ → E} {r t : ℝ}
    (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hL : 0 < L) (hrt : r ≠ t) (hs : L*|t-r| ≤ 1/(4*π)) (hε : 0 ≤ ε)
    (hout : ∀ x, L*|t-r| < chord x y → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε*|t-r|)
    (hr : (J.toContinuousLinearMap†) (w 0) = a r)
    (ht : (J.toContinuousLinearMap†) b = a t)
    (hresp : c*|t-r| ≤ ‖⟪a r,a t⟫_ℂ - ⟪a t,a r⟫_ℂ‖) :
    ((c-ε)/(2*(4*π*L)^3))/|t-r|^2 ≤ ‖w 0‖*‖b‖ :=
  growth q hw hL (abs_pos.mpr (sub_ne_zero.mpr hrt.symm)) hs hε hout hr ht hresp

theorem growth_exact {a : ℝ → E} {r t : ℝ}
    (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hL : 0 < L) (hrt : r ≠ t) (hs : L*|t-r| ≤ 1/(4*π))
    (hout : ∀ x, L*|t-r| < chord x y → ⟪w x,b⟫_ℂ = ⟪b,w x⟫_ℂ)
    (hr : (J.toContinuousLinearMap†) (w 0) = a r)
    (ht : (J.toContinuousLinearMap†) b = a t)
    (hresp : c*|t-r| ≤ ‖⟪a r,a t⟫_ℂ - ⟪a t,a r⟫_ℂ‖) :
    (c/(2*(4*π*L)^3))/|t-r|^2 ≤ ‖w 0‖*‖b‖ := by
  simpa only [sub_zero] using growth_time (a := a) (y := y) q hw hL hrt hs le_rfl
    (fun x hx => by rw [hout x hx,sub_self,norm_zero,zero_mul]) hr ht hresp

#print axioms growth_with_error
#print axioms growth
#print axioms growth_time
#print axioms growth_exact
end ADM.Slice.LocalForm
