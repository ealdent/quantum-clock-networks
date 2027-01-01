import ClockFlow.BypassGlobal

/-! An arbitrary real parameter in the global exponential cannot be
read by these experiments. No parameter labels the resident or selectors. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def phaseAt (t : ℝ) (z : ℂ) := Complex.exp ((t*z.re:ℝ)*Complex.I)

theorem phase_unitary (a : A.IsHermitian) (t : ℝ) :
    cfc (phaseAt t) A ∈ unitary (Operator I) := by
  have p : (fun z => star (phaseAt t z)*phaseAt t z) = (1 : ℂ → ℂ) := by
    funext z
    change (starRingEnd ℂ) (phaseAt t z)*phaseAt t z=1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phaseAt,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]
  have k : (cfc (phaseAt t) A)ᴴ * cfc (phaseAt t) A = 1 := by
    change star (cfc (phaseAt t) A) * cfc (phaseAt t) A = 1
    rw [← cfc_star,← cfc_mul _ _ A (A.finite_spectrum.continuousOn _)
      (A.finite_spectrum.continuousOn _),p,cfc_one ℂ A (show IsSelfAdjoint A from a).isStarNormal]
  exact unitary.mem_iff.mpr ⟨k,Matrix.mul_eq_one_comm.mp k⟩

theorem phase_allowed (a : A.IsHermitian) (k : ∀ i, Commute A (H i)) (t : ℝ) :
    allowed H (cfc (phaseAt t) A) :=
  ⟨phase_unitary a t,fun i => normal_commutes (show IsSelfAdjoint A from a).isStarNormal
    (k i) (by rw [a.eq]; exact k i) _⟩

theorem global_phase (i : D) (a : (H i).IsHermitian) (k : ∀ j, Commute (H i) (H j))
    (r : 0 ≤ R) (w : R ∈ symmetries H) (t : ℝ) :
    identical H R (cfc (phaseAt t) (H i)) 1 :=
  global_blind a (fun _ b => (central_iff.mp b _ ⟨i,Or.inl rfl⟩).symm)
    (phase_allowed a k t) r w

theorem constraint_phase (i : D) (a : (H i).IsHermitian) (k : ∀ j, Commute (H i) (H j))
    (r : 0 ≤ R) (w : R ∈ symmetries H) (s : H i*R=0) (t : ℝ) :
    allCounts H R (cfc (phaseAt t) (H i)) 1 :=
  zero_blind a (fun _ b => (central_iff.mp b _ ⟨i,Or.inl rfl⟩).symm)
    (phase_allowed a k t) r w s (by simp [phaseAt])

end ClockFlow.Repeat
