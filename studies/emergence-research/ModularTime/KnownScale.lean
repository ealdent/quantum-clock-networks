import ModularTime.SetScale

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable (C : Frame H) {a b : ℝ}

def raw (a t : ℝ) := C.expRay (node a t)
def dated (a t : ℝ) := unitRay (C.raw a t)

theorem raw_mem (p : 0 < a) (q : a < 1) (t : ℝ) : C.raw a t ∈ C.passed :=
  Or.inr ⟨node a t,(setting p q t).1,rfl⟩

theorem raw_nonzero (a t : ℝ) : C.raw a t ≠ 0 := by
  intro e
  have g := C.active (node a t)
  rw [raw] at e
  rw [e,inner_zero_right] at g
  exact zero_ne_one g

theorem unit_dated (a t : ℝ) : ‖C.dated a t‖ = 1 := normalized (C.raw_nonzero a t)

theorem raw_cross (p : 0 < a) (q : a < 1) (m : 0 < b) (n : b < 1) (t : ℝ) :
    ⟪C.raw a t,C.raw b t⟫_ℂ = ↑((2-a-b)/(a+b-2*a*b)) := by
  obtain ⟨j,u⟩ := setting p q t
  obtain ⟨h,w⟩ := setting m n t
  rw [raw,raw,node,node]
  conv_lhs => lhs;rw [expRay]
  rw [inner_add_left,C.active,inner_smul_left,C.inside h j,overlap_eq j h,u,w,aligned p q m n]

theorem raw_sq (p : 0 < a) (q : a < 1) (t : ℝ) : ‖C.raw a t‖^2 = 1/a := by
  apply Complex.ofReal_injective
  have h : 0 < a+a-2*a*a := by nlinarith
  rw [Complex.ofReal_pow,← square_ip,C.raw_cross p q p q,Complex.ofReal_inj]
  rw [div_eq_div_iff h.ne' p.ne']
  ring

theorem dated_prob (p : 0 < a) (q : a < 1) (t : ℝ) : prob C.g (C.dated a t) = a := by
  rw [prob,dated,unitRay,inner_smul_right,show ⟪C.g,C.raw a t⟫_ℂ = 1 from C.active _,
    mul_one,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_pow,C.raw_sq p q,
    one_div,inv_inv]

end Frame

end ModularTime.Comparison.Noise
end
