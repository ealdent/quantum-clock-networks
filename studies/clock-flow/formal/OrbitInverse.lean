import ClockFlow.LinearRange

/-! One phase outside the finite spectrum gives an inverse with all
the same commuting tests. The phase is a scalar chosen in a linear equation. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}

theorem central_one (S : Set (Operator I)) : (1:Operator I) ∈ central S :=
  fun _ _ => Commute.one_left _

theorem central_mul (a : A ∈ central S) (b : B ∈ central S) : A*B ∈ central S :=
  fun _ h => (a _ h).mul_left (b _ h)

theorem central_adj (s : selfClosed S) (a : A ∈ central S) : Aᴴ ∈ central S :=
  s.central _ a

theorem off_spectrum (A : Operator I) :
    ∃ z : ℂ, star z*z=1 ∧ IsUnit (z • (1:Operator I) - A) := by
  obtain ⟨t,h,k⟩ := (Set.Icc_infinite (show (0:ℝ)<1 from zero_lt_one)).exists_notMem_finite
    (A.finite_spectrum.image Complex.re)
  let z := liftPoint 1 t
  have bound : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  refine ⟨z,on_circle zero_lt_one bound,?_⟩
  rw [← Algebra.algebraMap_eq_smul_one,← spectrum.notMem_iff]
  exact fun q => k ⟨_,q,by simp [z,liftPoint]⟩

theorem resolvent (a : A ∈ central S) :
    ∃ (z : ℂ) (R : Operator I), star z*z=1 ∧ R ∈ central S ∧
      (z • (1:Operator I)-A)*R=1 := by
  obtain ⟨z,k,u⟩ := off_spectrum A
  refine ⟨z,↑u.unit⁻¹,k,?_,by simpa only [u.unit_spec] using u.unit.mul_inv⟩
  intro B b
  apply Commute.units_inv_left
  rw [u.unit_spec]
  exact ((Commute.one_left B).smul_left z).sub_left (a _ b)

end ClockFlow.Conserving
