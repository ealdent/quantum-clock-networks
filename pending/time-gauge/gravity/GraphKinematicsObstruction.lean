import GraphKinematicsSpatial

/-! # Obstruction on two bounded readings of the recovered spatial chart -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
variable (s : Positions D E) {p r : D}
  {q q' : Tensor D} {W W' : s.Potential} {T T' : s.Operator}

/-- An observed label invisible to the kinetic symbol commutes on all
tests, including with an arbitrary potential. -/
theorem vertical (h : s.Develops q W T) (h₁ : star p = p)
    (hz : ∀ b, q.G p b = 0) (a : D) :
    s.Product p (T (s.insertion a)) (T (s.insertion (p*a))) := by
  intro b
  apply sub_eq_zero.mp
  rw [s.current q W h,h₁,hz,hz,mul_zero,mul_zero,sub_zero,map_zero]

theorem transfer {v w x y : E} (h : star p = p) (hd : s.Total p)
    (hx : s.Product p v w) (hy : s.Product p x y) :
    ⟪w,x⟫_ℂ = ⟪v,y⟫_ℂ := by
  have ht : closure (Set.range (fun a : D => (s.J a,s.J (p*a)))) ⊆
      {z : E × E | ⟪z.2,x⟫_ℂ = ⟪z.1,y⟫_ℂ} := by
    apply closure_minimal _ (isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const))
    rintro _ ⟨a,rfl⟩
    change ⟪s.J (p*a),x⟫_ℂ = ⟪s.J a,y⟫_ℂ
    rw [←inner_conj_symm,←inner_conj_symm (s.J a) y,hy,h]
  exact ht (s.graph hd hx)

def Invisible (q q' : Tensor D) (p : D) : Prop :=
  star p = p ∧ s.Total p ∧ (∀ b, q.G p b = 0) ∧ ∀ b, q'.G p b = 0

theorem exchange (h : s.Develops q W T) (h' : s.Develops q' W' T')
    (hp : s.Invisible q q' p) (hr : s.Invisible q q' r) (a : D) :
    ⟪T (s.insertion (p*a)),T' (s.insertion (r*a))⟫_ℂ =
      ⟪T (s.insertion (r*a)),T' (s.insertion (p*a))⟫_ℂ := by
  rw [s.transfer hp.1 hp.2.1 (s.vertical h hp.1 hp.2.2.1 a)
       (s.vertical h' hp.1 hp.2.2.2 (r*a)),
    s.transfer hr.1 hr.2.1 (s.vertical h hr.1 hr.2.2.1 a)
       (s.vertical h' hr.1 hr.2.2.2 (p*a)),mul_left_comm p r]

def skew (T T' : s.Operator) (a p r : D) : ℂ :=
  ⟪T (s.insertion (p*a)),T' (s.insertion (r*a))⟫_ℂ -
    ⟪T' (s.insertion (p*a)),T (s.insertion (r*a))⟫_ℂ

theorem inactive (h : s.Develops q W T) (h' : s.Develops q' W' T')
    (hp : s.Invisible q q' p) (hr : s.Invisible q q' r) (a : D) :
    s.skew T T' a p r = s.skew T T' a r p := by
  have swap {b : D} (hb : s.Invisible q q' b) : s.Invisible q' q b :=
    ⟨hb.1,hb.2.1,hb.2.2.2,hb.2.2.1⟩
  rw [skew,skew,s.exchange h h' hp hr,s.exchange h' h (swap hp) (swap hr)]

/-- The two orders of testing cos and sin of a marked coordinate cannot
implement its spatial velocity. The unconstrained tail Z can be arbitrary.
The weak hypotheses do not require Z or X to lie in any position domain. -/
theorem marker_obstruction (h : s.Develops q W T) (h' : s.Develops q' W' T')
    (hp : s.Invisible q q' p) (hr : s.Invisible q q' r)
    (circle : p*p+r*r=1) (a : D) (Z X : E) (hx : ⟪s.J a,X⟫_ℂ ≠ 0)
    (h₁ : s.skew T T' a p r = ⟪s.J (r*(p*a)),Z⟫_ℂ + ⟪s.J (p*(p*a)),X⟫_ℂ)
    (h₂ : s.skew T T' a r p = ⟪s.J (p*(r*a)),Z⟫_ℂ - ⟪s.J (r*(r*a)),X⟫_ℂ) :
    False := by
  have he := s.inactive h h' hp hr a
  rw [h₁,h₂,mul_left_comm r p] at he
  apply hx
  rw [show a = p*(p*a)+r*(r*a) from by rw [←mul_assoc,←mul_assoc,←add_mul,circle,one_mul],
    map_add,inner_add_left]
  linear_combination he

end Positions
#print axioms Positions.vertical
#print axioms Positions.exchange
#print axioms Positions.marker_obstruction
end ADM.GraphKinematics
