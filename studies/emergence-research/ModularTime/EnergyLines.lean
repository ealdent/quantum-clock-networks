import ModularTime.Survey

/-! Simultaneous generic identification of the energy basis by a
finite, unordered set of exact matrices. No eigenbasis or dates are
given to the observer. The times are quantified under Lebesgue measure. -/
namespace ModularTime.Dates
open Set Real Finset MeasureTheory Module
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ}
variable (E : Fin (d+1) → ℝ) (R : Fin (d+1) → Fin (d+1) → ℂ)

theorem rescale (u : Fin (d+1) → ℂ) (a : ℂ) (t : ℝ) :
    population E R (a • u) t = ‖a‖^2 * population E R u t := by
  have q : sumDeriv E R (a • u) 0 t = (↑‖a‖^2:ℂ) * sumDeriv E R u 0 t := by
    rw [sumDeriv,sumDeriv,← Complex.conj_mul',mul_sum]
    exact sum_congr rfl fun k _ => by simp [coefficient];ring
  rw [population,population,q,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem eigenline (u : Fin (d+1) → ℂ) (h : ¬ several u) (t : ℝ) :
    population E R u t = population E R u 0 := by
  apply congrArg Complex.re
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases e : i = j
  · simp [e,coefficient,cell,frequency]
  by_cases a : u i = 0
  · simp [coefficient,a]
  have b : u j = 0 := by by_contra k;exact h ⟨i,j,e,a,k⟩
  simp [coefficient,b]

def exceptions (n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ i, bad (jet E R i) {p | several (line i p)} n

theorem cover (u : Fin (d+1) → ℂ) (h : several u) {T : Fin n → ℝ}
    (level : ℝ) (k : ∀ i, population E R u (T i) = level) : T ∈ exceptions E R n := by
  obtain ⟨i,j,ne,hi,hj⟩ := h
  let a := (u i)⁻¹
  let p : Parameters d := (i.removeNth (a • u),‖a‖^2 * level)
  have e : line i p = a • u := by
    have n : (a • u) i = 1 := inv_mul_cancel₀ hi
    change Fin.insertNth (α := fun _ => ℂ) i 1 (i.removeNth (a • u)) = a • u
    rw [← n,Fin.insertNth_self_removeNth]
  apply mem_iUnion.mpr
  refine ⟨i,p,?_,?_⟩
  · change several (line i p)
    rw [e]
    exact ⟨i,j,ne,mul_ne_zero (inv_ne_zero hi) hi,mul_ne_zero (inv_ne_zero hi) hj⟩
  intro l
  simp only [jet,if_true,e]
  exact sub_eq_zero.mpr ((rescale E R u a (T l)).trans (by rw [k]))

/-- In dimension D = d+1, 2D readings suffice almost surely.
A nonzero vector has constant population on the sample exactly
when it is an energy eigenvector. The same dates work for all vectors. -/
theorem recover (h : Function.Injective E) (v : visible R) (r : hermitian R)
    (enough : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ u : Fin (d+1) → ℂ,
      (∃ level, ∀ i, population E R u (T i) = level) ↔ ¬ several u := by
  have k : volume (exceptions E R n) = 0 :=
    measure_iUnion_null (fun i => chart_null E R h v r i enough)
  have avoid : ∀ᵐ T : Fin n → ℝ, T ∉ exceptions E R n := by
    rw [ae_iff]
    simpa using k
  filter_upwards [avoid] with T ht u
  constructor
  · rintro ⟨a,b⟩ act
    exact ht (cover E R u act a b)
  intro w
  exact ⟨_,fun i => eigenline E R u w (T i)⟩

end
end ModularTime.Dates
