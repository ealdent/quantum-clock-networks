import TorusHelixBase

/-! # The commuting tensor algebra and its divergence -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

theorem screw_act (h a b k d e : ℝ) :
    act (screw h a b) (screw k d e) =
      screw (h*k) (a*d+b*e) (a*e+b*d) := by
  funext i j; apply eval_ext; intro p
  fin_cases i <;> fin_cases j <;> simp [act,Fin.sum_univ_three,screw] <;>
    first | ring1 | linear_combination b*e * Real.sin_sq_add_cos_sq (p 0)

theorem screw_pair (h a b k d e : ℝ) :
    pair (screw h a b) (screw k d e) = constField (h*k + 2*(a*d+b*e)) := by
  apply eval_ext; intro p
  simp [pair,Fin.sum_univ_three,screw]
  linear_combination 2*b*e * Real.sin_sq_add_cos_sq (p 0)

theorem screw_trace (h a b : ℝ) :
    pair delta (screw h a b) = constField (h+2*a) := by
  rw [← screw_delta,screw_pair]
  simp

theorem screw_det (h a b : ℝ) :
    det (screw h a b) = constField (h*(a^2-b^2)) := by
  apply eval_ext; intro p
  simp [det,screw]
  left
  linear_combination -b^2 * Real.sin_sq_add_cos_sq (p 0)

theorem Shape.act (ha : Shape A) (hb : Shape B) : Shape (ADM.act A B) := by
  obtain ⟨h,a,b,rfl⟩ := ha; obtain ⟨k,d,e,rfl⟩ := hb
  exact ⟨_,_,_,screw_act ..⟩

theorem Shape.both (ha : Shape A) (hb : Shape B) : Shape (ADM.both A B) := by
  rw [both_act,sym_transpose ha.sym]
  exact ha.act (hb.act ha)

theorem Shape.pair (ha : Shape A) (hb : Shape B) : Scalar (ADM.pair A B) := by
  obtain ⟨h,a,b,rfl⟩ := ha; obtain ⟨k,d,e,rfl⟩ := hb
  exact ⟨_,screw_pair ..⟩

theorem Shape.div (ha : Shape A) : divT chart A = 0 := by
  obtain ⟨h,a,b,rfl⟩ := ha
  funext i
  fin_cases i <;> simp [divT,Fin.sum_univ_three,screw,Derivation.leibniz,d_sn,d_cs]

theorem Shape.flux (ha : Shape A) (hb : Shape B) : LatticeLift.flux A B = 0 := by
  obtain ⟨h,a,b,rfl⟩ := ha; obtain ⟨k,d,e,rfl⟩ := hb
  funext i
  fin_cases i <;> simp [LatticeLift.flux,Fin.sum_univ_three,screw,Derivation.leibniz,d_sn,d_cs]
  ring

#print axioms screw_act
#print axioms screw_pair
#print axioms Shape.flux

end ADM.Quantum.TorusAtlas.Helix
