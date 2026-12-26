import ClockFlow.Nullity

/-! Build the reference contact using only the proposed law and
independently calibrated probe tags. -/
noncomputable section
namespace ClockFlow.Tag
variable {R B C : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]

def trial (J : R →ₗ[ℂ] B) (S : B →ₗ[ℂ] R) (D : B →ₗ[ℂ] C) (P : C →ₗ[ℂ] B)
    (Q : R ≃ₗ[ℂ] C) (Y : C ≃ₗ[ℂ] R) (A : C ≃ₗ[ℂ] C) (r : ℂ) (nr : r ≠ 0) :
    Test R B C :=
  ⟨J,S,D,P,((Q.trans A.symm).trans Y).trans (LinearEquiv.neg ℂ),r,nr⟩

theorem matched {J : R →ₗ[ℂ] B} {S : B →ₗ[ℂ] R} {D : B →ₗ[ℂ] C} {P : C →ₗ[ℂ] B}
    {Q : R ≃ₗ[ℂ] C} {Y : C ≃ₗ[ℂ] R} {A : C ≃ₗ[ℂ] C} {r : ℂ} (nr : r ≠ 0)
    {L : B →ₗ[ℂ] B} (q : ∀ u, D (J u) = Q u) (y : ∀ w, S (P w) = Y w)
    (t : ∀ w, A w = r • w + D (L (P w))) :
    (trial J S D P Q Y A r nr).Matched L := by
  intro w
  simp [Test.reference,trial,q,y,t,Test.compressed]

end ClockFlow.Tag
