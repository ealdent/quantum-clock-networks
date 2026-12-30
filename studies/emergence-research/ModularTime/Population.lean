import ModularTime.Isolate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fourier decomposition of a population in a proposed energy line.
Take any Hermitian signal with all off-diagonal entries nonzero and
any simple Hamiltonian. Time comes in inverse-energy units. -/
namespace ModularTime.Dates
open Set Finset Real
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]
variable (E : I → ℝ) (R : I → I → ℂ)

def visible (R : I → I → ℂ) : Prop := ∀ i j, i ≠ j → R i j ≠ 0
def hermitian (R : I → I → ℂ) : Prop := ∀ i j, conj (R i j) = R j i
def several (u : I → ℂ) : Prop := ∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0
def cell (t : ℝ) (k : I × I) := R k.1 k.2 * Complex.exp (t * frequency E k)
def coefficient (u : I → ℂ) (t : ℝ) (k : I × I) := conj (u k.1) * cell E R t k * u k.2
def sumDeriv (u : I → ℂ) (m : ℕ) (t : ℝ) :=
  ∑ k, coefficient E R u t k * frequency E k ^ m
def population (u : I → ℂ) (t : ℝ) := (sumDeriv E R u 0 t).re

omit [Fintype I] in
theorem conj_beat (k : I × I) : conj (frequency E k) = frequency E k.swap := by
  simp [frequency]
  ring

omit [Fintype I] in
theorem conj_cell (h : hermitian R) (u : I → ℂ) (t : ℝ) (k : I × I) :
    conj (coefficient E R u t k) = coefficient E R u t k.swap := by
  simp [coefficient,cell,← Complex.exp_conj,conj_beat,h k.1 k.2]
  ring

theorem real_sum (h : hermitian R) (u : I → ℂ) (m : ℕ) (t : ℝ) :
    conj (sumDeriv E R u m t) = sumDeriv E R u m t := by
  unfold sumDeriv
  rw [map_sum]
  refine sum_bijective (Equiv.prodComm I I) (Equiv.prodComm _ _).bijective
    (fun _ => by simp) (fun k _ => ?_)
  rw [map_mul,map_pow,conj_beat,conj_cell E R h]
  rfl

theorem nonflat (h : Function.Injective E) (v : visible R) (r : hermitian R)
    (u : I → ℂ) (d : several u) (t : ℝ)
    (vanish : ∀ m : ℕ, (sumDeriv E R u (m+1) t).re = 0) : False := by
  obtain ⟨k,ne,lo,hi,nz,q⟩ := extreme E h u d
  have z (m : ℕ) : sumDeriv E R u (m+1) t = 0 := by
    have e := Complex.add_conj (sumDeriv E R u (m+1) t)
    rw [real_sum E R r,vanish,mul_zero,Complex.ofReal_zero,← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have p : coefficient E R u t k = 0 := by
    apply isolate (frequency E) (coefficient E R u t) z k nz
    intro i hc w
    apply q i _ _ w
    · intro n
      exact hc (by simp [coefficient,n])
    intro n
    exact hc (by simp [coefficient,n])
  exact mul_ne_zero (mul_ne_zero (by simpa using lo : conj (u k.1) ≠ 0)
    (mul_ne_zero (v _ _ ne) (Complex.exp_ne_zero _))) hi p

omit [Fintype I] in
theorem beat_d (u : I → ℂ) (m : ℕ) (t : ℝ) (k : I × I) :
    HasDerivAt (fun x => coefficient E R u x k * frequency E k ^ m)
      (coefficient E R u t k * frequency E k ^ (m+1)) t := by
  have g : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t))
  have h := (((((g.mul_const (frequency E k)).cexp).const_mul (R k.1 k.2)).const_mul
    (conj (u k.1))).mul_const (u k.2)).mul_const (frequency E k ^ m)
  unfold coefficient cell
  convert h using 1
  ring

theorem sum_d (u : I → ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (sumDeriv E R u m) (sumDeriv E R u (m+1) t) t :=
  HasDerivAt.fun_sum (A := fun k x => coefficient E R u x k * frequency E k ^ m)
    (fun k _ => beat_d E R u m t k)

end
end ModularTime.Dates
