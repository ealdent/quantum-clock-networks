import SliceLocalFormGrid

/-! A form-level projection estimate requiring one covariant vector orbit. -/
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

variable [CompleteSpace E] [CompleteSpace F]

/-- No products of field operators occur. The output vectors can come from
two separately defined fields tested on the one and same physical input. -/
theorem cubic (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hd : 0 < d) (hs : d ≤ 1/(4*π)) (hε : 0 ≤ ε)
    (hout : ∀ x, d < chord x y → ‖⟪w x,b⟫_ℂ - ⟪b,w x⟫_ℂ‖ ≤ ε) :
    ‖⟪(J.toContinuousLinearMap†) (w 0),(J.toContinuousLinearMap†) b⟫_ℂ -
      ⟪(J.toContinuousLinearMap†) b,(J.toContinuousLinearMap†) (w 0)⟫_ℂ‖ ≤
        ε + 2*‖w 0‖*‖b‖*(4*π*d)^3 := by
  obtain ⟨n,hn,ht,hr⟩ := SiteGrid.choose_grid zero_lt_one hd hs
  rw [div_one] at hr
  have hp := q.hull (w := mean w n) (mean_covariant hw n)
  rw [mean_project q hw hn] at hp
  rw [adjoint_inner_right,adjoint_inner_left]
  change J ((J.toContinuousLinearMap†) (w 0)) ∈ skewBall b (ε + 2*‖w 0‖*‖b‖*(4*π*d)^3)
  refine closure_minimal (convexHull_min ?_ (skew_convex _ _)) (skew_closed _ _) hp
  rintro _ ⟨z,rfl⟩
  refine (mean_bound hw hn ht hε hout z).trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem cubic_exact (q : Fixed J T) (hw : ∀ d x, T d (w x) = w (d+x))
    (hd : 0 < d) (hs : d ≤ 1/(4*π))
    (hout : ∀ x, d < chord x y → ⟪w x,b⟫_ℂ = ⟪b,w x⟫_ℂ) :
    ‖⟪(J.toContinuousLinearMap†) (w 0),(J.toContinuousLinearMap†) b⟫_ℂ -
      ⟪(J.toContinuousLinearMap†) b,(J.toContinuousLinearMap†) (w 0)⟫_ℂ‖ ≤
        2*‖w 0‖*‖b‖*(4*π*d)^3 := by
  simpa only [zero_add] using cubic q hw hd hs le_rfl (y := y)
    (fun x hx => by rw [hout x hx,sub_self,norm_zero])

omit [CompleteSpace E] [CompleteSpace F] in
/-- For possibly inaccurate projected outputs, debit the discrepancy of both
vectors. The exact branch has no calibration penalty. -/
theorem calibration (u v u' v' : E) :
    ‖⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ‖ ≤ ‖⟪u',v'⟫_ℂ - ⟪v',u'⟫_ℂ‖ +
      2*(‖u-u'‖*‖v‖ + ‖u'‖*‖v-v'‖) := by
  have err (p q : E) : ‖⟪p,q⟫_ℂ - ⟪q,p⟫_ℂ‖ ≤ 2 * (‖p‖*‖q‖) :=
    (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_eq
      (by ring))
  have h : ⟪u,v⟫_ℂ - ⟪v,u⟫_ℂ = (⟪u',v'⟫_ℂ - ⟪v',u'⟫_ℂ) +
      ((⟪u-u',v⟫_ℂ - ⟪v,u-u'⟫_ℂ) + (⟪u',v-v'⟫_ℂ - ⟪v-v',u'⟫_ℂ)) := by
    simp only [inner_sub_left,inner_sub_right]
    abel
  rw [h,mul_add]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (err _ _) (err _ _))))

#print axioms cubic
#print axioms cubic_exact
#print axioms calibration
end ADM.Slice.LocalForm
