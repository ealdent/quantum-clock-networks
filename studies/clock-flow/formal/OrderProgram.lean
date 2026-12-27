import ClockFlow.OrderBorn

/-! All choices and records can coexist in one pure state. Choice
amplitudes are independent of the data. Coherence between choices is retained. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
open Answer
variable {X Y R H : Operator I}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  {v : S × T → ℂ}

abbrev Index (S T A B : Type*) := (S × T) × (A × B)

def program (v : S × T → ℂ) (K : S → T → A → B → Operator I) (j : Index S T A B) :=
  v j.1 • K j.1.1 j.1.2 j.2.1 j.2.2

def cost (C : S → T → A → D → B → Operator I) (i : D) (j : Index S T A B) :=
  C j.1.1 j.1.2 j.2.1 i j.2.2

omit [DecidableEq I] in
theorem prob_scale (z : ℂ) (X : Operator I) :
    (z • X)ᴴ * (z • X)=Complex.normSq z • (Xᴴ*X) := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self]
  ext i j : 1
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

omit [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T] in
theorem program_full (k : full K) (u : ∑ d, Complex.normSq (v d)=1) :
    complete (program v K) := by
  rw [complete,Fintype.sum_prod_type]
  calc
    _ = ∑ d, Complex.normSq (v d) • (1:Operator I) := by
      apply sum_congr rfl
      rintro ⟨s,t⟩ _
      simp only [program,prob_scale,← smul_sum]
      exact congrArg (fun X : Operator I => Complex.normSq (v (s,t)) • X) (k s t)
    _ = 1 := by rw [← sum_smul,u,one_smul]

omit [DecidableEq I] [Fintype A] [Fintype B] [Fintype S] [Fintype T]
  [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T] in
theorem program_preserves (e : ∀ s t a, preserves E (C s t a) (K s t a))
    (v : S × T → ℂ) : preserves E (cost C) (program v K) := by
  rintro i ⟨⟨s,t⟩,a,b⟩
  simp only [cost,program,Matrix.mul_smul,Matrix.smul_mul,e s t a i b]

theorem internal [Nonempty I] (k : full K) (u : ∑ d, Complex.normSq (v d)=1)
    (e : ∀ s t a, preserves E (C s t a) (K s t a)) (i : D) :
    weight (stack (program v K) * bell I)=1 ∧
    balance (blockDiagonal (cost C i)) (E i) *
      ket (stack (program v K) * bell I)=0 :=
  pure_code (program_full k u) (program_preserves e v) i

end ClockFlow.Order
