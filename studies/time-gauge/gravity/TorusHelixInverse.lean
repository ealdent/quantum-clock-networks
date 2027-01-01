import TorusHelixAlgebra

/-! # Inverse and volume fields of a screw metric -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

theorem density (hq : (g z).q = screw h a b) :
    (g z).v = constField (Real.sqrt (h*(a^2-b^2))) := by
  apply eval_ext; intro p
  have hd := congrArg (eval p) (g_square z)
  rw [hq,screw_det,map_mul,eval_constField] at hd
  rw [eval_constField,← hd,Real.sqrt_mul_self (g_positive z p).le]

theorem det_pos (hq : (g z).q = screw h a b) : 0 < h*(a^2-b^2) := by
  have he := g_positive z 0
  rwa [density hq,eval_constField,Real.sqrt_pos] at he

theorem inverse (hq : (g z).q = screw h a b) :
    (g z).b = screw h⁻¹ (a/(a^2-b^2)) (-b/(a^2-b^2)) := by
  have hd := (det_pos hq).ne'
  have hh := left_ne_zero_of_mul hd
  have he := right_ne_zero_of_mul hd
  have hi : act (g z).q (screw h⁻¹ (a/(a^2-b^2)) (-b/(a^2-b^2))) = delta := by
    rw [hq,screw_act,mul_inv_cancel₀ hh,
      show a*(a/(a^2-b^2))+b*(-b/(a^2-b^2))=1 by field_simp; ring,
      show a*(-b/(a^2-b^2))+b*(a/(a^2-b^2))=0 by ring,screw_delta]
  calc
    _ = act (g z).b delta := (act_delta _).symm
    _ = _ := by rw [← hi,← act_assoc,(g z).inverse,delta_act]

theorem shape_inverse (hq : Shape (g z).q) : Shape (g z).b := by
  obtain ⟨h,a,b,he⟩ := hq
  exact ⟨_,_,_,inverse he⟩

theorem scalar_v (hq : Shape (g z).q) : Scalar (g z).v := by
  obtain ⟨h,a,b,he⟩ := hq
  exact ⟨_,density he⟩

theorem scalar_w (hq : Shape (g z).q) : Scalar (g z).w := by
  apply scalar_iff.mpr
  intro p
  apply mul_left_cancel₀ (g_positive z p).ne'
  conv_rhs => rw [scalar_iff.mp (scalar_v hq) p]
  rw [← map_mul,← map_mul,(g z).volume,map_one,map_one]

#print axioms inverse
#print axioms scalar_w

end ADM.Quantum.TorusAtlas.Helix
