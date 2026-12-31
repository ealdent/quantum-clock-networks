import GraphKinematicsObstruction

/-! # Contraction of a weighted velocity on an arbitrary complex input -/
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
variable (s : Positions D E) {q : Tensor D} {W : s.Potential} {T : s.Operator}

/-- Potential and phase terms both cancel from the real velocity sandwich,
even on a nonreal test a. -/
theorem square (h : s.Develops q W T) {p : D} (hp : star p=p) (a : D)
    {y : E} (hy : s.Product p (T (s.insertion a)) y) :
    (⟪T (s.insertion (p*a)) - y,s.J (p*a)⟫_ℂ).re =
      (⟪s.J a,s.J (q.G p p*a)⟫_ℂ).re := by
  let u := star a * p * q.G p a
  have he : star u = q.G p (star a) * (p * a) := by
    unfold u
    rw [star_mul,star_mul,hp,star_star,q.real,hp]
  have hh : star a*q.G p (p*a)-(p*a)*q.G p (star a) =
      star a*(q.G p p*a) + (u-star u) := by
    rw [q.prod_right,he]
    dsimp only [u]
    ring
  rw [inner_sub_left,hy,s.current q W h,hp,hh,s.pair,map_add,map_sub,
    ←s.conjugate,Complex.add_re,Complex.sub_re,Complex.conj_re,sub_self,add_zero]

open Classical in
def position (p : D) (x : E) : E :=
  if h : ∃ y, s.Product p x y then h.choose else 0

theorem product_position {p : D} {x y : E} (hy : s.Product p x y) : s.position p x = y := by
  have h := (show ∃ v, s.Product p x v from ⟨y,hy⟩)
  rw [position,dif_pos h]
  exact Product.unique s h.choose_spec hy

theorem insert_position (p a : D) : s.position p (s.J a) = s.J (p*a) :=
  s.product_position (s.product_eval p a)

theorem output_position [CompleteSpace E] (h : s.Develops q W T)
    {a : D} (hs : s.Score q (star a)) (p : D) :
    s.Product p (T (s.insertion a)) (s.position p (T (s.insertion a))) := by
  obtain ⟨y,hy⟩ := s.slot q W h hs p
  rwa [s.product_position hy]

end Positions
#print axioms Positions.square
#print axioms Positions.output_position
end ADM.GraphKinematics
