import GraphKinematicsTensor

/-! # Constructing the Hamiltonian, with an arbitrary real position potential -/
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
variable (s : Positions D E)

/-- A real potential. Values are only required as Hilbert vectors, so
curvature insertions need not belong to the kinetic test algebra. -/
structure Potential where
  V : D →ₗ[ℂ] E
  sym : ∀ a b, ⟪V a,s.J b⟫_ℂ = ⟪s.J a,V b⟫_ℂ
  mul : ∀ a b c, ⟪V (a*b),s.J c⟫_ℂ = ⟪V b,s.J (star a*c)⟫_ℂ

def bare : s.Potential where
  V := 0
  sym := by intros; simp
  mul := by intros; simp

/-- No product of two unbounded operators is assumed. This relation always
gives a unique result when it holds. On a concrete L² representation its
identification with a multiplier is a separate test-separation question. -/
def Product (p : D) (x y : E) : Prop :=
  ∀ b : D, ⟪y,s.J b⟫_ℂ = ⟪x,s.J (star p*b)⟫_ℂ

theorem Product.unique {p : D} {x y z : E} (h : s.Product p x y)
    (k : s.Product p x z) : y = z :=
  s.toTests.ext fun b => (h b).trans (k b).symm

theorem product_eval (a b : D) : s.Product a (s.J b) (s.J (a*b)) := by
  intro c
  rw [s.pair,s.pair,star_mul,mul_assoc]

variable (q : Tensor D) (W : s.Potential)

def matrix (a b : D) := s.energy q a b + ⟪W.V a,s.J b⟫_ℂ

def insertion (a : D) := s.J.rangeRestrict a

abbrev Operator := ↥(LinearMap.range s.J) →ₗ[ℂ] E

def Develops (H : s.Operator) := s.toTests.Realizes (s.matrix q W) H

theorem Develops.eval {H : s.Operator} (h : s.Develops q W H) (a b : D) :
    ⟪H (s.insertion a),s.J b⟫_ℂ = s.mean (q.G (star a) b) + ⟪W.V a,s.J b⟫_ℂ :=
  h.value a b

theorem Develops.constant {H : s.Operator} (h : s.Develops q W H) :
    H (s.insertion 1) = W.V 1 := by
  apply s.toTests.ext
  intro b
  rw [Develops.eval s q W h,star_one,q.zero_const,map_zero,zero_add]

theorem construct [CompleteSpace E] {S : Set D} (hs : Algebra.adjoin ℂ S = ⊤)
    (h : ∀ a ∈ S, s.Score q a) :
    ∃! H : s.Operator, s.Develops q W H := by
  let L (a : D) := s.mean.comp (q.G (star a)) + (innerSL ℂ (W.V a)).toLinearMap.comp s.J
  have h₁ (a b : D) : L a b = conj (L b a) := by
    change s.energy q a b + ⟪W.V a,s.J b⟫_ℂ = conj (s.energy q b a + ⟪W.V b,s.J a⟫_ℂ)
    rw [map_add,inner_conj_symm,s.hermitian q a b,W.sym]
  have h₂ (a : D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖L a b‖ ≤ C * ‖s.J b‖ := by
    obtain ⟨C,hC,hb⟩ := s.generated q hs h (star a) 1
    simp only [one_mul] at hb
    refine ⟨C+‖W.V a‖,by positivity,fun b => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb b) (norm_inner_le_norm (W.V a) _))
  obtain ⟨H,hH⟩ := s.toTests.realize L h₁ h₂
  refine ⟨H,hH,fun K hK => ?_⟩
  exact Tests.Realizes.unique s.toTests hK hH

/-- A weighted score for a single generator supplies the multiplier domain
of the Hamiltonian output at that generator. -/
theorem slot [CompleteSpace E] {H : s.Operator} (h : s.Develops q W H)
    {a : D} (hp : s.Score q (star a)) (p : D) :
    ∃ v : E, s.Product p (H (s.insertion a)) v := by
  obtain ⟨C,hC,hb⟩ := hp (star p)
  let l := s.mean.comp ((LinearMap.mul ℂ D (star p)).comp (q.G (star a)))
  obtain ⟨y,_,hy⟩ := s.toTests.represent (l:=l) hC hb
  let e := q.G (star a) (star p)
  refine ⟨y+s.J (star e)+W.V (p*a),fun b => ?_⟩
  have hi : ⟪y,s.J b⟫_ℂ = s.mean (star p * q.G (star a) b) := hy b
  rw [inner_add_left,inner_add_left,hi,s.pair,star_star,W.mul,
    Develops.eval s q W h,q.prod_right,map_add]
  rw [mul_comm e b]

end Positions
#print axioms Positions.construct
#print axioms Positions.slot
end ADM.GraphKinematics
