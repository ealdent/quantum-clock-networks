import ClockFlow.FluxCoupling

/-! Exact equivalence, and a realization that is stationary even
for independent choices of the common diagonal spectrum. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : Edge I} {p : I → ℝ}

theorem difference (p : I → ℝ) (h : Skew A) (x y : I × I) (n : y ≠ x.swap) :
    diff (state p A) x y = 0 := by
  rw [diff]
  by_cases t : x=y
  · subst y
    rcases x with ⟨i,j⟩
    rw [state_diag p h,state_diag p h,Prod.swap_prod_mk,mass_symm p h i j,sub_self]
  rw [off p A x y t n,off p A x.swap y.swap (by simpa using t)
    (fun e => n (by simpa using congrArg Prod.swap e)),sub_self]

theorem recover (p : I → ℝ) (h : Skew A) : exchange (state p A) = A := by
  funext i j
  by_cases t : i=j
  · subst j
    rw [exchange,state_diag p h,Complex.ofReal_im,skew_diag h,mul_zero]
  simp [state,phaseBlock,exchange,t,link,Complex.mul_im]
  ring

variable [Nonempty I]

theorem realize (h : Skew A) (f : Feasible p A) :
    ∃ W, Coupling p W ∧ Conserves W ∧ Fits W A := by
  obtain ⟨g,b⟩ := f
  have sk := residual_skew h g
  have u := coupled sk b
  refine ⟨_,u,conserve _ _,?_⟩
  intro B C k
  rw [read_exchange u.pos.isHermitian (difference p sk) k.1.herm k.2.1.herm,
    recover p sk,same_flux g A k]

theorem characterization (h : Skew A) :
    (∃ W, Coupling p W ∧ Fits W A) ↔ Feasible p A := by
  constructor
  · rintro ⟨W,k,f⟩
    exact necessity k h f
  intro b
  obtain ⟨W,k,_,f⟩ := realize h b
  exact ⟨W,k,f⟩

end ClockFlow.Flux.Record
