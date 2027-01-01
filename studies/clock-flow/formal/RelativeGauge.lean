import ClockFlow.RelativeLocal

/-! Rigidity up to one independent phase per distinct energy.
Use all matrix units inside a given energy block. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

omit [Fintype L] [DecidableEq L] in
def central (e : I → ℝ) (U : Obs I) := ∀ A, Across e e A → U*A=A*U

def blockPhase (e : I → ℝ) (d : I → ℂ) :=
  (∀ i, conj (d i) * d i = 1) ∧ ∀ i j, e i=e j → d i=d j

variable {U : Obs I}

theorem gauge (m : ∀ i, e i=f (c i)) (a : Function.Injective f)
    (r : Reversible U) : preserves e (pair c * U) ↔ central e U := by
  have k (A : Obs I) (b : Across e e A) :
      pull (pair c * U) (here L A) = Uᴴ*A*U := by
    calc
      _ = Uᴴ * pull (pair c) (here L A) * U := by
        simp only [pull,conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [keep m a A b]
  constructor
  · intro h A b
    have v := (k A b).symm.trans (h A b)
    calc
      _ = U * (Uᴴ*A*U) := congrArg (U*·) v.symm
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.2,Matrix.one_mul]
  intro h A b
  rw [k A b,Matrix.mul_assoc,← h A b,← Matrix.mul_assoc,r.1,Matrix.one_mul]

theorem cell_law (h : central e U) {i j : I} (s : e i = e j) :
    U * Matrix.single i j 1 = Matrix.single i j 1 * U := by
  apply h
  intro p q n
  by_cases a : i=p
  · subst p
    by_cases b : j=q
    · subst q
      exact s
    simp [b] at n
  simp [a] at n

theorem central_form (r : Reversible U) :
    central e U ↔ ∃ d, blockPhase e d ∧ U=diagonal d := by
  constructor
  · intro h
    have z : U = diagonal (fun i => U i i) := by
      ext i j : 1
      by_cases t : i=j
      · rw [t,diagonal_apply_eq]
      have u := congrArg (fun V : Obs I => V i j) (cell_law h (i:=j) rfl)
      simpa [mul_single_apply_same,single_mul_apply_of_ne _ _ _ _ _ t,diagonal_apply,t] using u
    refine ⟨_,⟨?_,?_⟩,z⟩
    · intro i
      have q := congrArg (fun V : Obs I => V i i) r.1
      rw [z] at q
      simpa [Matrix.mul_apply,diagonal_apply,apply_ite star,ite_mul] using q
    intro i j p
    have u := congrArg (fun V : Obs I => V i j) (cell_law h p)
    simpa [mul_single_apply_same,single_mul_apply_same] using u
  rintro ⟨d,b,rfl⟩ A h
  ext i j : 1
  rw [diagonal_mul,mul_diagonal]
  by_cases a : A i j=0
  · simp [a]
  rw [b.2 _ _ (h i j a),mul_comm]

end ClockFlow.RelativeCode
