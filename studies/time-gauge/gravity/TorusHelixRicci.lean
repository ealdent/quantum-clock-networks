import TorusHelixConnection
import TorusHelixInverse

/-! # Full spatial Ricci tensor and scalar curvature -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

set_option maxHeartbeats 4500000 in
theorem curvature (b H A B : ℝ) :
    ricci chart (symbols b H A B) =
      screw (-(b^2/2)*(A^2-B^2)) (H*b^2*A/2) (H*(b-b^2*B)/2) := by
  rw [ricci,symbols_trace]
  apply by_three <;> apply by_three <;> apply eval_ext <;> intro p
  all_goals simp [dT,act,slice,jac,Fin.sum_univ_three,screw,symbols,
    Derivation.leibniz,d_half,d_sn,d_cs,show eval p (half R) = 1/2 from rfl]
  all_goals ring_nf
  all_goals rw [show Real.sin (p 0) ^ 2 = 1 - Real.cos (p 0) ^ 2 from
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)]; ring

theorem metric_ricci (hq : (g z).q = screw h a b) :
    ricci chart (g z).G =
      screw (-(b^2/2)*((a/(a^2-b^2))^2-(-b/(a^2-b^2))^2))
        (h⁻¹*b^2*(a/(a^2-b^2))/2) (h⁻¹*(b-b^2*(-b/(a^2-b^2)))/2) := by
  rw [show (g z).G = levi chart (g z).q (g z).b from rfl,hq,inverse hq,connection,curvature]

theorem shape_ricci (hq : Shape (g z).q) : Shape (ricci chart (g z).G) := by
  obtain ⟨h,a,b,he⟩ := hq
  exact ⟨_,_,_,metric_ricci he⟩

theorem scalar_ric (hq : Shape (g z).q) : Scalar (g z).ric :=
  (shape_inverse hq).pair (shape_ricci hq)

theorem scalar_value (hq : (g z).q = screw h a b) :
    (g z).ric = constField (-(b^2)/(2*(h*(a^2-b^2)))) := by
  have hd := (det_pos hq).ne'
  have hh := left_ne_zero_of_mul hd
  have he := right_ne_zero_of_mul hd
  rw [Metric.ric,inverse hq,metric_ricci hq,screw_pair]
  congr 1
  field_simp
  ring

theorem scalar_neg (hq : (g z).q = screw h a b) (hb : b ≠ 0) (p : Point) :
    eval p (g z).ric < 0 := by
  rw [scalar_value hq,eval_constField]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hb))
    (mul_pos zero_lt_two (det_pos hq))

#print axioms metric_ricci
#print axioms scalar_neg

end ADM.Quantum.TorusAtlas.Helix
