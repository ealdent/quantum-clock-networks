import ClockFlow.OrbitExtend

/-! A Hermitian generalized inverse, with zero on the kernel.
Only the finite spectrum is used. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}

def reciprocal (A : Operator I) := cfc (fun z : ℂ => z⁻¹) A

theorem reciprocal_adj (a : A.IsHermitian) : (reciprocal A)ᴴ=reciprocal A := by
  let f := fun z : ℂ => z⁻¹
  have m : Set.EqOn (fun z => star (f z)) f (spectrum ℂ A) := by
    intro z h
    have e := SpectrumRestricts.real_iff.mp (show IsSelfAdjoint A from a).spectrumRestricts z h
    change star z⁻¹ = z⁻¹
    rw [e]
    simp
  change star (cfc f A)=cfc f A
  rw [← cfc_star,cfc_congr m]

theorem reciprocal_identity (a : A.IsHermitian) : A * reciprocal A * A=A := by
  let f := fun z : ℂ => z⁻¹
  have m : Set.EqOn (fun z => (z*f z)*z) id (spectrum ℂ A) := by
    intro z _
    simp [f]
  have k := cfc_id ℂ A (show IsSelfAdjoint A from a).isStarNormal
  calc
    _ = cfc (id:ℂ → ℂ) A * cfc f A * cfc (id:ℂ → ℂ) A := by rw [k]; rfl
    _ = _ := by
      rw [← cfc_mul _ _ A (A.finite_spectrum.continuousOn _) (A.finite_spectrum.continuousOn _),
        ← cfc_mul _ _ A (A.finite_spectrum.continuousOn _) (A.finite_spectrum.continuousOn _)]
      exact (cfc_congr m).trans k

theorem reciprocal_here (a : A.IsHermitian) (h : A ∈ central S) :
    reciprocal A ∈ central S :=
  fun _ q => normal_commutes (show IsSelfAdjoint A from a).isStarNormal (h _ q)
    (by rw [a.eq]; exact h _ q) _

end ClockFlow.Conserving
