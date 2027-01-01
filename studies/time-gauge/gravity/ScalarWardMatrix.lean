import ScalarWardEdges

/-! # Symmetry and exact weak smearing formulae -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

theorem metric_eq (x y : V) :
    ⟪x,y⟫_ℝ = bottom x * bottom y + form (upper x) (upper y) +
      form (lower x) (lower y) + roof x * roof y := rfl

theorem dot_apply (x y : Drift) : dotMap x y = dot x y := rfl
theorem cross_apply (x y : Drift) : crossMap x y = Electric.cross x y := rfl
@[simp] theorem bottom_mk (a b : ℝ) (p q : Body) : bottom (mk a p q b) = a := rfl
@[simp] theorem upper_mk (a b : ℝ) (p q : Body) : upper (mk a p q b) = p := rfl
@[simp] theorem lower_mk (a b : ℝ) (p q : Body) : lower (mk a p q b) = q := rfl
@[simp] theorem roof_mk (a b : ℝ) (p q : Body) : roof (mk a p q b) = b := rfl
theorem dot_flux (f : R) (U : Drift) :
    avg (dot (grad f) U) = avg (f * (-chart.div U)) := by
  have hx : dot (grad f) U = act U f := by
    simp only [dot,grad_at,act,Fin.sum_univ_three,mul_comm]
  rw [hx,show f * (-chart.div U) = -(chart.div U * f) by ring,map_neg]
  have h := top_zero U f
  rw [map_add] at h
  linarith

theorem dot_zero (U : Drift) : dot 0 U = 0 := by simp [dot]
theorem dot_scale_real (c : ℝ) (U V : Drift) : dot (c • U) V = c • dot U V := by
  simp only [dot,Pi.smul_apply,smul_mul_assoc,smul_add]

theorem dot_plus (U V W : Drift) : dot U (V+W) = dot U V + dot U W := by
  simp only [dot,Pi.add_apply,mul_add]
  ring

theorem avg_grad (f g : R) (U : Drift) :
    avg (g * dot (grad f) U) = avg (dot (grad f) (g • U)) := by
  rw [dot_swap _ (g • U),dot_scale,dot_swap U]

theorem avg_cross (f : R) (U V : Drift) :
    dot (Electric.cross (grad f) U) V = dot (grad f) (Electric.cross U V) := by
  rw [dot_swap (grad f)]
  exact triple_rotate _ _ _

theorem avg_minus (f : R) (U V : Drift) :
    dot (-Electric.cross (grad f) V) U = dot (grad f) (Electric.cross U V) := by
  simp [dot,Electric.cross]
  ring

/-- A single first-derivative response for each edge. -/
theorem matrix_zero (f : R) (x y : V) :
    ⟪b₀ f x,y⟫_ℝ = bottom x * avg (f*(upper y).1) + bottom y * avg (f*(upper x).1) := by
  simp only [b₀_apply,start,metric_eq,form,bottom_mk,upper_mk,lower_mk,roof_mk,
    Prod.fst_zero,Prod.snd_zero,dot_zero,zero_mul,map_zero,smul_mul_assoc,map_smul,
    smul_eq_mul,add_zero]
  ring

theorem matrix_one (f : R) (x y : V) :
    ⟪b₁ f x,y⟫_ℝ =
    avg (dot (grad f) ((blend x).1 • (upper y).2.1)) +
    avg (dot (grad f) ((blend y).1 • (upper x).2.1)) := by
  simp only [b₁_apply,first,metric_eq,form,bottom_mk,upper_mk,lower_mk,roof_mk,
    dot_apply,dot_zero,zero_mul,map_zero,add_zero,zero_add,dot_scale,← avg_grad]
  rw [show (blend y).1 = (upper y).1 + (lower y).1 from rfl,add_mul,map_add,
    mul_comm (upper y).1,mul_comm (lower y).1]
  abel

theorem matrix_two (f : R) (x y : V) :
    ⟪b₂ f x,y⟫_ℝ =
    avg (dot (grad f) (Electric.cross (blend x).2.1 (upper y).2.2)) +
    avg (dot (grad f) (Electric.cross (blend y).2.1 (upper x).2.2)) := by
  simp only [b₂_apply,second,metric_eq,form,bottom_mk,upper_mk,lower_mk,roof_mk,
    cross_apply,dot_zero,zero_mul,map_zero,add_zero,zero_add,avg_cross]
  rw [← avg_minus,← avg_minus,
    show (blend y).2.1 = (upper y).2.1 + (lower y).2.1 from rfl,dot_plus,map_add]
  rw [avg_minus]
  ring

theorem matrix_three (f : R) (x y : V) :
    ⟪b₃ f x,y⟫_ℝ =
    roof x * avg (dot (grad f) (blend y).2.2) +
    roof y * avg (dot (grad f) (blend x).2.2) := by
  simp only [b₃_apply,finish,metric_eq,form,bottom_mk,upper_mk,lower_mk,roof_mk,
    dot_apply,dot_zero,zero_mul,map_zero,add_zero,zero_add,dot_scale_real,map_smul,
    smul_eq_mul]
  rw [show (blend y).2.2 = (upper y).2.2 + (lower y).2.2 from rfl,dot_plus,map_add]
  ring

#print axioms matrix_zero
#print axioms matrix_one
#print axioms matrix_two
#print axioms matrix_three
end ADM.Quantum.ScalarWard.Four
