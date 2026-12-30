import ModularTime.Ground

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def mark (t : ℝ) := Coordinate.mk 1 t zero_lt_one

variable {F : Coordinate → Coordinate} (h : ∀ p q, inverse (F p) (F q) = inverse p q)
include h

theorem same_width {p q : Coordinate} (e : p.a = q.a) : (F p).a = (F q).a := by
  rw [← equal_scale,h]
  exact (equal_scale _ _).mpr e

theorem gap (p q : Coordinate) :
    ((F q).t-(F p).t)*p.a*q.a = (q.t-p.t)*(F p).a*(F q).a := by
  have e := congrArg Complex.im (h p q)
  rw [elapsed,elapsed,div_eq_div_iff (mul_pos (F p).pos (F q).pos).ne'
    (mul_pos p.pos q.pos).ne'] at e
  simpa only [mul_assoc] using e

/-- There are no residual nonlinear changes of date or independent
choices of time offsets for different widths. Even an embedding
is one common dilation followed by one common translation. -/
theorem affine :
    ∃ b t : ℝ, 0 < b ∧ ∀ p, (F p).a = b * p.a ∧ (F p).t = b^2 * p.t + t := by
  let p := mark 0
  let q := mark 1
  have k : (F q).a = (F p).a := same_width h rfl
  have a := gap h p q
  rw [k,show p.a=1 from rfl,show q.a=1 from rfl,
    show p.t=0 from rfl,show q.t=1 from rfl] at a
  refine ⟨(F p).a,(F p).t,(F p).pos,?_⟩
  intro r
  have u := gap h p r
  have v := gap h q r
  rw [show p.a=1 from rfl,show p.t=0 from rfl] at u
  rw [show q.a=1 from rfl,show q.t=1 from rfl,k] at v
  have l : (F r).a = (F p).a * r.a := by
    apply mul_left_cancel₀ (F p).pos.ne'
    linear_combination v - u + r.a * a
  refine ⟨l,?_⟩
  apply mul_right_cancel₀ r.pos.ne'
  rw [l] at u
  linear_combination u

end ModularTime.RayModel
end
