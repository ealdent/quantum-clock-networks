import ClockFlow.BypassDark

/-! Every unitary function of a conserved Hermitian charge commutes
with every allowed control. A function fixed at zero acts as the identity
there, including on the amplitudes of controlled alternatives. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

theorem global_blind {f : ℂ → ℂ} (a : A.IsHermitian)
    (b : ∀ B ∈ symmetries H, Commute A B)
    (u : allowed H (cfc f A)) (r : 0 ≤ R) (w : R ∈ symmetries H) :
    identical H R (cfc f A) 1 := by
  apply (linear_criterion u (idle H) r w).mpr
  rw [conjTranspose_one,Matrix.one_mul]
  refine full_implies (fun B y => normal_commutes (show IsSelfAdjoint A from a).isStarNormal
    (b B y) ?_ f) R
  rw [a.eq]
  exact b B y

theorem value_at_zero (a : A.IsHermitian) (f : ℂ → ℂ) (s : A*R=0) :
    cfc f A*R=f 0 • R := by
  let g := fun z : ℂ => (f z-f 0)/z
  have m : (fun z => f z-f 0)=(fun z : ℂ => g z*id z) := by
    funext z
    by_cases h : z=0
    · simp [h]
    exact (div_mul_cancel₀ _ h).symm
  have h := (show IsSelfAdjoint A from a).isStarNormal
  have y : cfc f A-algebraMap ℂ (Operator I) (f 0)=cfc g A * A := by
    calc
      _ = cfc (fun z => f z-f 0) A := by
        rw [cfc_sub f (fun _ => f 0) A (A.finite_spectrum.continuousOn _)
          (A.finite_spectrum.continuousOn _),cfc_const (f 0) A h]
      _ = _ := by
        rw [m,cfc_mul g id A (A.finite_spectrum.continuousOn _)
          (A.finite_spectrum.continuousOn _),cfc_id ℂ A h]
  have v := congrArg (· * R) y
  dsimp only at v
  rw [Matrix.sub_mul,Matrix.mul_assoc,s,Matrix.mul_zero,sub_eq_zero] at v
  exact v.trans (Algebra.smul_def _ R).symm

theorem zero_blind {f : ℂ → ℂ} (a : A.IsHermitian)
    (b : ∀ B ∈ symmetries H, Commute A B)
    (u : allowed H (cfc f A)) (r : 0 ≤ R) (w : R ∈ symmetries H)
    (s : A*R=0) (k : f 0=1) : allCounts H R (cfc f A) 1 := by
  rw [any_grade u (idle H) r w,← linear_criterion u (idle H) r w]
  exact ⟨global_blind a b u r w,by rw [value_at_zero a f s,k,one_smul,Matrix.one_mul]⟩

end ClockFlow.Repeat
