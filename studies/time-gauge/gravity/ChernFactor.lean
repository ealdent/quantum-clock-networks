import ChernPolynomialSection
import WeightCollapse

/-! # The ideal killed by all positive unit-lapse solutions

The normal form of a test is its unique representative polynomial in
the integrated connection observable. Multiplication by a discarded
label generates the kernel, independently of the target vector space.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

theorem lift_one : liftPolynomial 1 = start Allowed := by
  apply OrderTest.ext
  intro z
  rw [lift_eval,eval_one]
  exact (seed_apply z).symm

theorem lift_shift (P : ℂ[X]) :
    liftPolynomial (X*P) = Weight.insert label_allowed (liftPolynomial P) := by
  apply OrderTest.ext
  intro z
  rw [lift_eval,eval_mul,eval_X,insert_val,mult_apply,lift_eval]

theorem poly_start : polynomial (start Allowed) = 1 := polynomial_seed

theorem poly_shift (p : Test) :
    polynomial (Weight.insert label_allowed p) = X * polynomial p := polynomial_mult_label p

theorem poly_base {a : L} (ha : Base a) (p : Test) :
    polynomial (Weight.insert (Or.inl ha : Allowed a) p) = 0 := polynomial_mult_base ha p

variable {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
def Drops (F : Test →ₗ[ℂ] Y) : Prop :=
  ∀ a (ha : Base a) p, F (Weight.insert (Or.inl ha : Allowed a) p) = 0

theorem Drops.shift {F : Test →ₗ[ℂ] Y} (h : Drops F) :
    Drops (F.comp (Weight.insert label_allowed)) := by
  intro a ha p
  rw [LinearMap.comp_apply,insert_comm,h a ha]

theorem normal_form (p : Test) : ∀ F : Test →ₗ[ℂ] Y, Drops F →
    F p = F (liftPolynomial (polynomial p)) := by
  refine Weight.induction (fun p => ∀ F : Test →ₗ[ℂ] Y, Drops F →
      F p = F (liftPolynomial (polynomial p))) ?_ ?_ ?_ ?_ p
  · intro F _
    rw [poly_start,lift_one]
  · intro x y hx hy F h
    rw [map_add,map_add,map_add,map_add,hx F h,hy F h]
  · intro c x hx F h
    rw [map_smul,map_smul,map_smul,map_smul,hx F h]
  · intro a ha x hx F h
    rcases ha with hb | rfl
    · rw [h a hb,poly_base hb,map_zero,map_zero]
    · rw [poly_shift,lift_shift]
      exact hx _ h.shift

theorem factor_iff (F : Test →ₗ[ℂ] Y) :
    Drops F ↔ ∃! A : ℂ[X] →ₗ[ℂ] Y, F = A.comp polynomial := by
  constructor
  · intro h
    refine ⟨F.comp liftPolynomial,LinearMap.ext fun p => normal_form p F h,?_⟩
    intro A e
    apply LinearMap.ext
    intro P
    rw [LinearMap.comp_apply,e,LinearMap.comp_apply,polynomial_lift]
  · rintro ⟨A,e,_⟩ a ha p
    rw [e,LinearMap.comp_apply,poly_base ha,map_zero]

#print axioms lift_one
#print axioms lift_shift
#print axioms Drops.shift
#print axioms normal_form
#print axioms factor_iff
end ADM.Quantum.Chern
