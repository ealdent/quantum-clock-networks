import ClockFlow.LinearCircle

/-! The representation of a Hermitian matrix as a scaled sum
of two unitaries respects every specified commutation constraint. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

theorem lift_back (a : A.IsHermitian) :
    let W := cfc (liftPoint (radius A)) A
    A=(radius A/2:ℂ) • (W+Wᴴ) := by
  let f := liftPoint (radius A)
  have s : IsSelfAdjoint A := a
  have p : Set.EqOn id (fun z => (radius A/2:ℂ)*(f z+star (f z))) (spectrum ℂ A) := by
    intro z h
    exact (lift_sum (radius_pos A) (SpectrumRestricts.real_iff.mp s.spectrumRestricts z h).symm).symm
  calc
    _ = cfc (id:ℂ→ℂ) A := (cfc_id ℂ A s.isStarNormal).symm
    _ = _ := by
      rw [cfc_congr p,cfc_const_mul _ _ A (A.finite_spectrum.continuousOn _),
        cfc_add A f (fun z => star (f z)) (A.finite_spectrum.continuousOn _) (A.finite_spectrum.continuousOn _),
        cfc_star]
      rfl

theorem lift_preserves (a : A.IsHermitian) (u : Commute A Q) :
    Commute (cfc (liftPoint (radius A)) A) Q :=
  normal_commutes (show IsSelfAdjoint A from a).isStarNormal u (by rwa [a.eq]) _

theorem from_hermitian (a : A.IsHermitian) :
    ∃ (U : Operator I) (r : ℂ), U ∈ unitary (Operator I) ∧ A=r • (U+Uᴴ) ∧
      ∀ Q, Commute A Q → Commute U Q :=
  ⟨_,_,lift_unit a,lift_back a,fun _ => lift_preserves a⟩

end ClockFlow.Conserving
