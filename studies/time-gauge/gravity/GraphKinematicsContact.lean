import GraphKinematicsConstruct

/-! # The full contact and velocity identities on the generated algebra -/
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
variable (s : Positions D E) (q : Tensor D) (W : s.Potential)
    {H : s.Operator}

/-- First commutator. Its matrix elements depend on the lapse and the
inserted position only through their contracted first-order vector field. -/
theorem current (h : s.Develops q W H) (p a b : D) :
    ⟪H (s.insertion (p*a)),s.J b⟫_ℂ - ⟪H (s.insertion a),s.J (star p*b)⟫_ℂ =
      s.mean (star a*q.G (star p) b - b*q.G (star p) (star a)) := by
  rw [Develops.eval s q W h,Develops.eval s q W h,W.mul,star_mul,q.prod,
      q.prod_right (star a),q.sym (star a) (star p),map_add,map_add,map_sub]
  ring

/-- Velocity agreement on all inputs follows from agreement of the
underlying geometric contractions, with no condition on the potentials. -/
theorem local_current {q' : Tensor D} {W' : s.Potential} {K : s.Operator}
    (h : s.Develops q W H) (h' : s.Develops q' W' K)
    (p p' : D) (he : ∀ b, q.G (star p) b = q'.G (star p') b)
    (a : D) {x y : E} (hx : s.Product p (H (s.insertion a)) x)
    (hy : s.Product p' (K (s.insertion a)) y) :
    H (s.insertion (p*a)) - x = K (s.insertion (p'*a)) - y := by
  apply s.toTests.ext
  intro b
  rw [inner_sub_left,inner_sub_left,hx b,hy b,s.current q W h,
    s.current q' W' h',he,he]

/-- The product rule determines the coefficient and sign of the
mixed double commutator. The middle terms are position products of
actual Hilbert outputs, with their domains identified explicitly. -/
theorem double (h : s.Develops q W H) (p r a : D) {x y z : E}
    (hx : s.Product p (H (s.insertion (r*a))) x)
    (hy : s.Product r (H (s.insertion (p*a))) y)
    (hz : s.Product (p*r) (H (s.insertion a)) z) :
    H (s.insertion (p*(r*a))) - x - y + z = (-2:ℂ) • s.J (q.G p r*a) := by
  apply s.toTests.ext
  intro b
  rw [inner_add_left,inner_sub_left,inner_sub_left,hx b,hy b,hz b,
    s.current q W h p (r*a) b,star_mul p r,mul_comm (star r) (star p),mul_assoc,
    inner_smul_left,s.pair,star_mul (q.G p r),q.real,show ∀ a b c : ℂ, a-b+c=a-(b-c) from fun a b c => by ring]
  rw [s.current q W h p a (star r*b),←map_sub]
  have he : (star (r*a)*q.G (star p) b-b*q.G (star p) (star (r*a))) -
        (star a*q.G (star p) (star r*b)-(star r*b)*q.G (star p) (star a)) =
         -(star a*q.G (star p) (star r)*b) - (star a*q.G (star p) (star r)*b) := by
    rw [star_mul,q.prod_right,q.prod_right]
    ring
  rw [he,map_sub,map_neg,map_neg,map_ofNat]
  ring

theorem all_products [CompleteSpace E] {S : Set D} (hs : Algebra.adjoin ℂ S = ⊤)
    (hg : ∀ a ∈ S, s.Score q a) (h : s.Develops q W H) (p r a : D) :
    ∃ x y z : E, s.Product p (H (s.insertion (r*a))) x ∧
      s.Product r (H (s.insertion (p*a))) y ∧
      s.Product (p*r) (H (s.insertion a)) z ∧
      H (s.insertion (p*(r*a))) - x - y + z = (-2:ℂ) • s.J (q.G p r*a) := by
  have hd (v w : D) := s.slot q W h (a:=v) (s.generated q hs hg (star v)) w
  obtain ⟨x,hx⟩ := hd (r*a) p
  obtain ⟨y,hy⟩ := hd (p*a) r
  obtain ⟨z,hz⟩ := hd a (p*r)
  exact ⟨x,y,z,hx,hy,hz,s.double q W h p r a hx hy hz⟩

end Positions
#print axioms Positions.current
#print axioms Positions.local_current
#print axioms Positions.double
#print axioms Positions.all_products
end ADM.GraphKinematics
