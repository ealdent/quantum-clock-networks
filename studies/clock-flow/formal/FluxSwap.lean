import ClockFlow.FluxCounterexample

/-! A pair of binary charge-preserving observables. Their expected
values can be estimated without local superposition measurements. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
variable {I : Type*}

def Phases (u : I → ℂ) := ∀ i, u i * conj (u i) = 1
def testValue [Fintype I] (W : Double I) (u : I → ℂ) :=
  ∑ x : I × I, (W x x.swap * (conj (u x.1) * u x.2)).re
def swivel [DecidableEq I] (u : I → ℂ) : Double I :=
  Matrix.of fun x y => if x = y.swap then conj (u y.1) * u y.2 else 0

variable [DecidableEq I]

theorem twist_herm (u : I → ℂ) : (swivel u).IsHermitian := by
  apply IsHermitian.ext
  intro x y
  by_cases h : x = y.swap
  · subst x
    simp [swivel,mul_comm]
  have k : y ≠ x.swap := fun e => h (by rw [e,Prod.swap_swap])
  simp [swivel,k,h]

variable [Fintype I]

theorem twist_unit {u : I → ℂ} (h : Phases u) : swivel u * swivel u = 1 := by
  ext x y : 1
  rw [Matrix.mul_apply,sum_eq_single y.swap]
  · by_cases e : x=y
    · subst x
      simp only [swivel,of_apply,Prod.swap_swap,if_true,one_apply_eq]
      change conj (u y.2) * u y.1 * (conj (u y.1) * u y.2) = 1
      calc
        _ = (u y.1 * conj (u y.1)) * (u y.2 * conj (u y.2)) := by ring
        _ = _ := by rw [h,h,one_mul]
    simp [swivel,e,one_apply_ne e]
  · intro z _ n
    simp [swivel,n]
  simp

omit [Fintype I] in
theorem twist_conserves (u : I → ℂ) : Conserves (swivel u) := by
  intro E x y h
  by_cases e : x = y.swap
  · subst x; exact add_comm _ _
  simp [swivel,e] at h

theorem measured (W : Double I) (u : I → ℂ) :
    (trace (W * swivel u)).re = testValue W u := by
  rw [trace,Complex.re_sum,testValue]
  apply sum_congr rfl
  intro x _
  rw [diag_apply,Matrix.mul_apply,sum_eq_single x.swap]
  · simp [swivel]
  · intro y _ h
    simp [swivel,h]
  simp

end ClockFlow.Flux.Record
