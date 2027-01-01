import GraphKinematicsDual

/-! # The required estimate on individual local symbols

No sign hypothesis on the kinetic tensor. In particular the scalar
conformal direction may have negative square.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

/-- Real symmetric biderivation on a complex algebra of position tests. -/
structure Tensor (D : Type) [CommRing D] [Algebra ℂ D] [StarRing D] where
  G : D →ₗ[ℂ] D →ₗ[ℂ] D
  sym (a b : D) : G a b = G b a
  prod (a b c : D) : G (a*b) c = a * G b c + b * G a c
  real (a b : D) : star (G a b) = G (star a) (star b)

/-- The pairing identity is automatic for square-integrable tests
under ordinary multiplication, including unbounded tests. -/
structure Positions (D E : Type) [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] extends Tests D E where
  pairing (a b : D) : ⟪J a,J b⟫_ℂ = ⟪J 1,J (star a*b)⟫_ℂ

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Tensor
variable (q : Tensor D)

theorem prod_right (a b c : D) : q.G a (b*c) = b*q.G a c + c*q.G a b := by
  rw [q.sym,q.prod,q.sym c a,q.sym b a]

theorem zero_const (b : D) : q.G 1 b = 0 := by
  have h := q.prod 1 1 b
  rw [one_mul,one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

end Tensor

namespace Positions
variable (s : Positions D E) (q : Tensor D)

def mean : D →ₗ[ℂ] ℂ := (innerSL ℂ (s.J 1)).toLinearMap.comp s.J

theorem pair (a b : D) : ⟪s.J a,s.J b⟫_ℂ = s.mean (star a*b) :=
  s.pairing a b

theorem conjugate (a : D) : conj (s.mean a) = s.mean (star a) := by
  change conj ⟪s.J 1,s.J a⟫_ℂ = _
  rw [inner_conj_symm,s.pair,mul_one]

/-- A weighted first-order score test for the direction G(a,·). -/
def Score (a : D) : Prop :=
  ∀ w : D, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : D, ‖s.mean (w * q.G a b)‖ ≤ C * ‖s.J b‖

theorem score_const (r : ℂ) : s.Score q (algebraMap ℂ D r) := by
  intro w
  refine ⟨0,le_rfl,fun b => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,
    q.zero_const,smul_zero,mul_zero,map_zero,norm_zero,zero_mul]

theorem score_add {a b : D} (ha : s.Score q a) (hb : s.Score q b) :
    s.Score q (a+b) := by
  intro w
  obtain ⟨A,hA,h⟩ := ha w
  obtain ⟨B,hB,k⟩ := hb w
  refine ⟨A+B,add_nonneg hA hB,fun d => ?_⟩
  rw [map_add,LinearMap.add_apply,mul_add,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h d) (k d))

theorem score_mul {a b : D} (ha : s.Score q a) (hb : s.Score q b) :
    s.Score q (a*b) := by
  intro w
  obtain ⟨A,hA,h⟩ := hb (w*a)
  obtain ⟨B,hB,k⟩ := ha (w*b)
  refine ⟨A+B,add_nonneg hA hB,fun d => ?_⟩
  rw [q.prod,mul_add,←mul_assoc,←mul_assoc,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h d) (k d))

theorem generated {S : Set D} (hs : Algebra.adjoin ℂ S = ⊤)
    (h : ∀ a ∈ S, s.Score q a) (x : D) : s.Score q x := by
  have hx : x ∈ Algebra.adjoin ℂ S := by rw [hs]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => exact s.score_const q r
  | add a b _ _ ha hb => exact s.score_add q ha hb
  | mul a b _ _ ha hb => exact s.score_mul q ha hb

def energy (a b : D) : ℂ := s.mean (q.G (star a) b)

theorem hermitian (a b : D) : s.energy q a b = conj (s.energy q b a) := by
  unfold energy
  rw [s.conjugate,q.real,star_star,q.sym b]

/-- The operator exists on the entire test range when the score test
holds on generators. No a priori operator, cutoff, or closability is assumed. -/
theorem kinetic [CompleteSpace E] {S : Set D} (hs : Algebra.adjoin ℂ S = ⊤)
    (h : ∀ a ∈ S, s.Score q a) :
    ∃ K : ↥(LinearMap.range s.J) →ₗ[ℂ] E, s.toTests.Realizes (s.energy q) K := by
  apply s.toTests.realize (fun a => s.mean.comp (q.G (star a))) (s.hermitian q)
  intro a
  obtain ⟨C,hC,hb⟩ := s.generated q hs h (star a) 1
  simp only [one_mul] at hb
  exact ⟨C,hC,hb⟩

end Positions
#print axioms Positions.generated
#print axioms Positions.kinetic
end ADM.GraphKinematics
