import GraphCurvatureMarks

/-! # Polarization removes the transport term and detects movement of a mark -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

open Curvature (Frame unit)
abbrev Entry := I × I
abbrev Mat := ADM.Tensor ℂ
def atEntry (p : Entry) (T : Mat) := T p.1 p.2

/-- Principal first derivative after subtracting the two curvature variations.
The universal factor iκ/2 goes outside this expression. -/
def slope (k : I) (T : Mat) (Y : Vec ℂ) : Mat := fun a b =>
  unit k a * applyVec T Y b + unit k b * applyVec T Y a - Y k * T a b

def minor (T U : Mat) (p r : Entry) :=
  atEntry p T * atEntry r U - atEntry p U * atEntry r T

theorem without_transport (k : I) (T : Mat) (Y : Vec ℂ) (p r : Entry) :
    minor T (slope k T Y) p r =
      atEntry p T * (unit k r.1 * applyVec T Y r.2 + unit k r.2 * applyVec T Y r.1) -
      (unit k p.1 * applyVec T Y p.2 + unit k p.2 * applyVec T Y p.1) * atEntry r T := by
  unfold minor atEntry slope
  ring

/-- In dimension ≥2 a nonzero Z cannot make all e_k ⊗ Z + Z ⊗ e_k
multiples of the same nonzero tensor T. Here Z = T Y. -/
theorem polarized (T : Mat) (Y : Vec ℂ)
    (h : ∀ k p r, minor T (slope k T Y) p r = 0) : applyVec T Y = 0 := by
  by_cases ht : T = 0
  · subst T
    funext i
    simp [applyVec]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
  change T a b ≠ 0 at hb
  funext j
  by_contra hv
  change applyVec T Y j ≠ 0 at hv
  have hj : T j j ≠ 0 := by
    intro h₀
    have he := h j (a,b) (j,j)
    rw [without_transport] at he
    simp only [atEntry,unit,h₀,ite_true,mul_zero,sub_zero,one_mul] at he
    have hu := (mul_eq_zero.mp he).resolve_left hb
    exact hv (by linear_combination hu/2)
  obtain ⟨i,hi⟩ := exists_ne j
  have he := h i (j,j) (i,j)
  rw [without_transport] at he
  simp only [atEntry,unit,if_neg hi,ite_true,one_mul,zero_mul,add_zero,sub_zero] at he
  exact hv ((mul_eq_zero.mp he).resolve_left hj)

#print axioms without_transport
#print axioms polarized

end ADM.GraphKinematics.Skew
