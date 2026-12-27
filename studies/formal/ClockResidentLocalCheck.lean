import Formal.ClockResidentCell

/-! The check is a single-cell projection. On the three admissible
words use the direction (1,-1,-1). Describe the local density matrix
by its quadratic form so that the dimension of the rest can vary. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset ComplexConjugate
variable {R : Type} [Fintype R] (P : Pages R)

def projection : Pages R :=
  ⟨fun r => residual P r / 3, fun r => -residual P r / 3, fun r => -residual P r / 3⟩

omit [Fintype R] in
theorem projector : projection (projection P) = projection P := by
  have e : residual (projection P) = residual P := by
    funext r
    simp only [projection,residual]
    ring
  exact congrArg (fun v : R → ℂ => Pages.mk (fun r => v r / 3)
    (fun r => -v r / 3) (fun r => -v r / 3)) e

def inner (P Q : Pages R) :=
  Law.inner P.dark Q.dark + Law.inner P.off Q.off + Law.inner P.lit Q.lit

theorem self_adjoint (Q : Pages R) :
    inner P (projection Q) = inner (projection P) Q := by
  simp only [inner,projection,residual,Law.inner,← sum_add_distrib,map_add,map_sub,map_neg,
    map_div₀,map_ofNat]
  refine sum_congr rfl fun r _ => ?_
  ring

def norm (P : Pages R) := Law.mass P.dark + Law.mass P.off + Law.mass P.lit

theorem born (h : balanced P) : norm (projection P) / norm P = reject P := by
  have hp : norm P = 4 := by unfold norm; linarith [h.1,h.2]
  rw [hp,norm,reject,Law.mass,Law.mass,Law.mass,Law.mass,← sum_add_distrib,← sum_add_distrib]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp [projection,Complex.normSq_apply]
  ring

def form (a b c : ℂ) := Law.mass (fun r => a * P.dark r + b * P.off r + c * P.lit r)

/-- Every local matrix element agrees with a fair lamp encoded by
the dark word and a lit report of its answer. Overall mass is four. -/
def Ideal := ∀ a b c : ℂ, form P a b c = Complex.normSq (a+b) + Complex.normSq (a+c)

theorem tests (h : Ideal P) :
    balanced P ∧ Law.mass P.off = 1 ∧ Law.mass P.lit = 1 ∧ reject P = 0 := by
  have a : Law.mass P.dark = 2 := by simpa [form,one_add_one_eq_two] using h 1 0 0
  have b : Law.mass P.off = 1 := by simpa [form] using h 0 1 0
  have c : Law.mass P.lit = 1 := by simpa [form] using h 0 0 1
  refine ⟨⟨a,by rw [b,c]; norm_num⟩,b,c,?_⟩
  have z : Law.mass (residual P) = 0 := by
    have j := h 1 (-1) (-1)
    have e : form P 1 (-1) (-1) = Law.mass (residual P) := by
      unfold form
      congr 1
      funext r
      unfold residual
      ring
    simpa [e] using j
  rw [reject,z,zero_div]

def lamp : Pages Bool :=
  ⟨fun _ => 1, fun x => if x then 0 else 1, fun x => if x then 1 else 0⟩

theorem prototype : Ideal lamp := by
  intro a b c
  simp [form,Law.mass,lamp,add_comm]

/-- Any joint measurement on the inaccessible part may be included
here by keeping its outcome and a residual basis label. -/
def applyOutside {S : Type} (L : (R → ℂ) →ₗ[ℂ] (S → ℂ)) : Pages S :=
  ⟨L P.dark,L P.off,L P.lit⟩

theorem outside {S : Type} [Fintype S] (L : (R → ℂ) →ₗ[ℂ] (S → ℂ))
    (hL : ∀ v, Law.mass (L v) = Law.mass v) (hp : Ideal P) :
    Ideal (applyOutside P L) := by
  intro a b c
  have e := hL (a • P.dark + b • P.off + c • P.lit)
  rw [map_add,map_add,map_smul,map_smul,map_smul] at e
  exact e.trans (hp a b c)

end ClockNetwork.Resident.Ring.Cell
