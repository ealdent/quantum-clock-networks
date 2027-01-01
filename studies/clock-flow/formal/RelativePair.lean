import ClockFlow.RelativePull

/-! A compensating register puts every energy eigenstate in
one common sector of an additive conserved charge. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

def matchCharge (e : I → ℝ) (f : L → ℝ) (x : L × I) := e x.2 - f x.1

def pair (c : I → L) : Matrix (L × I) I ℂ :=
  Matrix.of fun x i => if x=(c i,i) then 1 else 0

theorem pair_iso (c : I → L) : (pair c)ᴴ * pair c = 1 := by
  ext i j : 1
  by_cases a : i=j <;> simp [Matrix.mul_apply,pair,one_apply,a,mul_ite,Ne.symm]

theorem fixed_charge (m : ∀ i, e i = f (c i)) :
    energy (matchCharge e f) * pair c = 0 := by
  ext x i : 1
  rw [energy,diagonal_mul]
  by_cases t : x=(c i,i) <;> simp [matchCharge,m,pair,t]

omit [Fintype L] in
theorem pair_entry (c : I → L) (A : Obs I) (x y : L × I) :
    onlySide (pair c) A x y = if x.1=c x.2 ∧ y.1=c y.2 then A x.2 y.2 else 0 := by
  rcases x with ⟨l,i⟩
  rcases y with ⟨k,j⟩
  rw [onlySide,Matrix.mul_apply,sum_eq_single j]
  · rw [Matrix.mul_apply,sum_eq_single i]
    · by_cases a : l=c i <;> by_cases b : k=c j <;> simp [pair,a,b]
    · intro p _ n
      simp [pair,Ne.symm n]
    simp
  · intro p _ n
    simp [pair,Ne.symm n]
  simp

omit [Fintype L] in
theorem legal_cells (m : ∀ i, e i = f (c i)) (u : Function.Injective f) :
    side (pair c) = diagonal (fun x => if matchCharge e f x = 0 then (1:ℂ) else 0) := by
  ext ⟨l,i⟩ ⟨k,j⟩ : 1
  rw [← one_side,pair_entry]
  simp only [diagonal_apply,Prod.mk.injEq,matchCharge,sub_eq_zero,m,u.eq_iff,one_apply]
  by_cases a : i=j
  · subst j
    by_cases b : l=k <;> by_cases d : l=c i <;> simp_all [eq_comm]
  simp [a]

theorem all_legal {A : Obs (L × I)} (m : ∀ i, e i = f (c i)) (u : Function.Injective f) :
    energy (matchCharge e f) * A = 0 ↔ side (pair c) * A = A := by
  rw [energy,legal_cells m u]
  constructor
  · intro h
    ext x y : 1
    have a := congrArg (fun M : Obs (L × I) => M x y) h
    simp only [diagonal_mul,zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at a
    rcases a with b|b <;> simp [diagonal_mul,b]
  intro h
  ext x y : 1
  have a := congrArg (fun M : Obs (L × I) => M x y) h
  by_cases b : matchCharge e f x=0
  · simp [diagonal_mul,b]
  simp [diagonal_mul,b] at a
  simp [diagonal_mul,← a]

end ClockFlow.RelativeCode
