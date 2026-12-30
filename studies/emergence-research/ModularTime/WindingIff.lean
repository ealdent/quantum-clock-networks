import ModularTime.WindingMeasure

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory

def fits (μ : Measure ℝ) (t u v d : ℝ) :=
  entry μ u = 0 ∧ entry μ v = C t ∧ entry μ (v-u) = S t ∧
    entry μ d = 0 ∧ entry μ (d-u) = 0

/-- The feasible members of this analytic five-edge family are precisely
    the rational parameters. Even the sixth edge can be fitted then. -/
theorem exactCriterion {t : ℝ} (p : 0 < C t*S t) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ u v d, fits μ t u v d) ↔
      ∃ x : ℚ, (x:ℝ) = 4*t := by
  constructor
  · rintro ⟨μ,pr,u,v,d,a,b,c,y,z⟩
    by_contra ne
    have r := fourSettings (t := t) ne p μ u v d a b c
    norm_num [y,z] at r
  · rintro ⟨x,hx⟩
    let q := (x.den : ℤ)
    let F := 4*(2:ℝ)*q+1
    have h : 0 < (q:ℝ) := by unfold q; exact_mod_cast x.den_pos
    have eq : (x.num:ℝ)-4*q*t = 0 := by
      rw [Rat.cast_def] at hx
      have a := (div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℝ) ≠ 0)).mp hx
      unfold q; push_cast; linarith
    have rows := designRows (useDesign (t := t) (r := x.num) (M := 2) h (by norm_num))
    rw [eq,zero_div,show defect 0 = 0 by rw [defect,c0];norm_num] at rows
    refine ⟨atoms F q,inferInstance,1/4,((2:ℤ)*x.num+t)/F,1/(8*q),?_⟩
    simp only [fits,atomicEntry]
    simp only [sub_zero,mul_one,mul_zero] at rows
    exact ⟨rows.1, rows.2.1, rows.2.2.1, rows.2.2.2.1, rows.2.2.2.2.1⟩

end ModularTime.Windings

