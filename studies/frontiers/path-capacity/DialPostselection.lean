import Frontiers.path_capacity.extensions.DialRate

/-! A full success interval for the three-date clock. Both endpoints are included and the same target marginal is held fixed throughout. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace Example
open PathClock.Dial

theorem permitted (q : ℝ) : possibleAt clock law q ↔ 0 ≤ q ∧ q ≤ rate := by
  let v : Fin 3 → ℝ := ![1-q-(-q*B),1-q*top,1-q*bottom]
  have e : 1-q+(-q*B)+(1-q) = 1-q*top + (1-q*bottom) := by
    linear_combination q * Example.sum
  have f : (1-q+(-q*B))*(1-q)-2*(-q*A)^2 = (1-q*top)*(1-q*bottom) := by
    linear_combination q * Example.sum - q^2 * Example.det
  have H := PathCode.reflected (1-q) (1-q) (-q*A) (-q*B)
  have m : univ.val.map H.eigenvalues = univ.val.map v :=
    PathCode.by_roots H (PathCode.split _ _ _ _ _ _ e f)
  rw [filter_iff,real_test,H.posSemidef_iff_eigenvalues_nonneg,rate,
    le_div_iff₀ (zero_lt_one.trans largest.1)]
  constructor
  · rintro ⟨p,h⟩
    have t : v 1 ∈ univ.val.map v := Multiset.mem_map.mpr ⟨1,mem_univ _,rfl⟩
    rw [← m] at t
    obtain ⟨i,_,w⟩ := Multiset.mem_map.mp t
    exact ⟨p,sub_nonneg.mp ((h i).trans_eq w : 0 ≤ 1 - q*top)⟩
  rintro ⟨p,h⟩
  refine ⟨p,fun i => ?_⟩
  have t : H.eigenvalues i ∈ univ.val.map H.eigenvalues := Multiset.mem_map.mpr
    ⟨i,mem_univ i,rfl⟩
  rw [m] at t
  obtain ⟨j,_,w⟩ := Multiset.mem_map.mp t
  rw [← w]
  fin_cases j <;> simp [v] <;>
    linarith [mul_le_mul_of_nonneg_left largest.2.1 p,mul_le_mul_of_nonneg_left largest.2.2 p]

theorem exact_rate : possibleAt clock law rate ∧
    (∀ q, possibleAt clock law q → q ≤ rate) ∧
    0.57662948 < rate ∧ rate < 0.57662950 :=
  ⟨(permitted _).mpr ⟨by linarith [certified.1],le_rfl⟩,fun q h => ((permitted q).mp h).2,
   certified⟩

end Example

end
end RemoteTime
