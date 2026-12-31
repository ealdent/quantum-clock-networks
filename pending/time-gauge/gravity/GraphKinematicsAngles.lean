import GraphKinematicsPrincipal

/-! # A finite list of directions and entries distinguishes every Hessian response -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate
namespace Curvature

/-- k = e_i + e_j. Diagonal choices give twice a coordinate vector. -/
def unit (i : I) : Vec ℂ := fun j => if i = j then 1 else 0

abbrev Axis := I × I
def ray (k : Axis) : Vec ℂ := unit k.1 + unit k.2
def dyad (k : Axis) := outer (ray k) (ray k)

theorem ray_ne (k : Axis) : ray k ≠ 0 := by
  intro he
  have hh := congrFun he k.1
  simp [ray,unit] at hh
  split at hh <;> norm_num at hh

theorem spans (L : Matrix →ₗ[ℂ] Matrix) (hl : ∀ k, L (dyad k) = 0)
    {Q : Matrix} (hq : Sym Q) : L Q = 0 := by
  let C (i j : I) := outer (unit i) (unit j) + outer (unit j) (unit i)
  have h (i j : I) : L (C i j) = 0 := by
    have e : C i j = dyad (i,j) - (1/4:ℂ) • (dyad (i,i) + dyad (j,j)) := by
      funext a b
      simp only [C,dyad,ray,outer,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,map_sub,map_smul,map_add,hl,hl,hl,zero_add,smul_zero,sub_zero]
  have he : Q = (1/2:ℂ) • ∑ i, ∑ j, Q i j • C i j := by
    funext a b
    simp [C,unit,outer,Finset.sum_apply,mul_add,Finset.sum_add_distrib,hq b a]
    ring
  rw [he,map_smul,map_sum]
  simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]

abbrev Probe := Axis × Axis
def read (p : Probe) (T : Matrix) := T p.1.1 p.1.2 + T p.2.1 p.2.2

theorem separate {T U : Matrix}
    (ht : T ≠ 0) (h : ∀ p, read p T * read p U = 0) : U = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change T i j ≠ 0 at hj
  have hh (k l : I) : T k l * U k l = 0 := by
    have hb := h ((k,l),(k,l))
    simp only [read] at hb
    linear_combination hb/4
  have hu := (mul_eq_zero.mp (hh i j)).resolve_left hj
  funext k l
  have he := h ((i,j),(k,l))
  simp only [read,hu,zero_add,add_mul,hh,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hj

/-- If all sideband products vanish, no nonzero marked tensor can be
present where the lapse product is nonzero. Scaling may vary by ray. -/
theorem inject (g : Frame) (T : Matrix) (f : Axis → ℂ) (L : ℂ)
    (hf : ∀ k, f k ≠ 0)
    (h : ∀ k p, (f k * read p T) * (f k * L * read p (principal g T (dyad k))) = 0) :
    T = 0 ∨ L = 0 := by
  by_contra! hn
  have hm (k : Axis) : principal g T (dyad k) = 0 := by
    apply separate hn.1
    intro p
    have h₁ := h k p
    rw [show f k * read p T * (f k * L * read p (principal g T (dyad k))) =
      f k * (f k * L) * (read p T * read p (principal g T (dyad k))) by ring] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (hf k) (mul_ne_zero (hf k) hn.2))
  have hx := spans _ hm g.sq
  rw [isotropic] at hx
  exact hn.1 ((smul_eq_zero.mp hx).resolve_left (by norm_num))

end Curvature
#print axioms Curvature.ray_ne
#print axioms Curvature.spans
#print axioms Curvature.inject
end ADM.GraphKinematics
