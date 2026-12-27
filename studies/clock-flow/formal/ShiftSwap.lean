import ClockFlow.ShiftZero

/-! Ask whether the two compensated labels are symmetric under
exchange. This is a sharp conserving yes/no question. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

def symmetric (i j : I) := (1/2:ℂ) • (1+Conserving.swap i j)

theorem swap_here (q : same e i j) : Conserving.swap i j ∈ symmetries (charges e) := by
  refine entries.mpr fun a b m l => ?_
  have p : Equiv.swap i j a=b := by
    by_contra t
    simp [Conserving.swap,t] at m
  rw [← p]
  by_cases h : a=i
  · rw [h,Equiv.swap_apply_left,q l]
  by_cases k : a=j
  · rw [k,Equiv.swap_apply_right,q l]
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem symmetric_here (q : same e i j) : symmetric i j ∈ symmetries (charges e) :=
  (symmetries _).smul_mem _ ((symmetries _).add_mem (here_one _) (swap_here q))

theorem symmetric_sharp (i j : I) : IsStarProjection (symmetric i j) := by
  constructor
  · change symmetric i j * symmetric i j=symmetric i j
    have h := before (swap_unit i j)
    rw [swap_adj] at h
    simp only [symmetric,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one,h]
    module
  change (symmetric i j)ᴴ=_
  simp [symmetric,swap_adj]

theorem exchange_ray (i j : I) : Conserving.swap i j * ray j=single i j 1 := by
  ext a b : 1
  by_cases h : j=b
  · subst b
    rw [ray,mul_single_apply_same]
    by_cases e : i=a
    · subst a
      simp [Conserving.swap]
    have p : Equiv.swap i j a≠j := by
      intro t
      exact e ((Equiv.swap i j).injective ((Equiv.swap_apply_left i j).trans t.symm))
    simp [Conserving.swap,p,e]
  simp [ray,h,Ne.symm h]

end ClockFlow.Shifts
