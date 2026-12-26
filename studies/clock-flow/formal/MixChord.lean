import ClockFlow.MixMass

/-! Exact single-coordinate phases by prescribing their real part.
These are algebraic parameters without a duration. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem circle {x : ℝ} (l : -1 ≤ x) (u : x ≤ 1) :
    ∃ z : ℂ, Complex.normSq z=1 ∧ z.re=x := by
  have a : 0 ≤ 1-x*x := by nlinarith
  refine ⟨⟨x,Real.sqrt (1-x*x)⟩,?_,rfl⟩
  rw [Complex.normSq_mk,← sq (Real.sqrt _),Real.sq_sqrt a]
  ring

theorem remove_phase {p : ℝ} (r : p ≤ 1/2) :
    ∃ z : ℂ, Complex.normSq z=1 ∧ z ≠ 1 ∧
      (conj z-1)*(1+(z-1)*(p:ℂ)) = -z := by
  have a : 0 < 2*(1-p) := by linarith
  obtain ⟨z,h,t⟩ := circle (x:=(1-2*p)/(2*(1-p)))
    ((le_div_iff₀ a).mpr (by linarith)) ((div_le_iff₀ a).mpr (by linarith))
  have y : (z.re:ℂ) * (2*(1-(p:ℂ))) = 1-2*(p:ℂ) := by
    exact_mod_cast (eq_div_iff a.ne').mp t
  have e : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self,h,Complex.ofReal_one]
  have d : z+conj z=2*(z.re:ℂ) := by simp [Complex.add_conj]
  refine ⟨z,h,?_,?_⟩
  · intro f
    rw [f,Complex.one_re] at t
    linarith [(eq_div_iff a.ne').mp t]
  linear_combination (p:ℂ)*e + (1-(p:ℂ))*d + y

theorem to_mass {p t : ℝ} (q : 0 < p) (l : 0 ≤ t) (u : t ≤ 4*p) :
    ∃ z : ℂ, Complex.normSq z=1 ∧ Complex.normSq (z-1)*p=t := by
  obtain ⟨z,h,k⟩ := circle (x:=1-t/(2*p))
    (by rw [le_sub_comm,div_le_iff₀ (show 0 < 2*p by positivity)]; linarith)
    (sub_le_self _ (by positivity))
  have w := (div_eq_iff (show 2*p ≠ 0 by positivity)).mp
    (show t/(2*p) = 1-z.re by rw [k]; ring)
  refine ⟨z,h,?_⟩
  rw [Complex.normSq_sub,h,Complex.normSq_one,map_one,mul_one]
  linarith

end ClockFlow.Mixing
