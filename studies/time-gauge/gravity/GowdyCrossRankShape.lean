import GowdyCrossRankBase

/-! # Exact criterion for a common diagonal orbit frame

A fixed basis diagonalizes a family precisely when the shape coordinates
(ψ, T exp(−φ)) lie on one vertical line or one circle centered on the
horizontal axis. The filter can describe a neighborhood or an entire region.
No regularity or field equation is needed for this algebraic criterion. -/

noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {p : ℝ × ℝ} {a b c d : ℝ}

/-- One invertible constant matrix works throughout the selected region. -/
def DiagonalOn (φ ψ : Field) (l : Filter (ℝ × ℝ)) : Prop :=
  ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ᶠ q in l, orbitCross φ ψ a b c d q = 0

theorem orbitCross_zero_iff (φ ψ : Field) (a b c d : ℝ) (p : ℝ × ℝ) :
    orbitCross φ ψ a b c d p = 0 ↔
      a*c*(p.1*Real.exp (-φ p))^2 + (b+a*ψ p)*(d+c*ψ p) = 0 := by
  have hy : fiberY φ p = fiberZ φ p * (p.1*Real.exp (-φ p))^2 := by
    rw [fiberY,fiberZ,Real.exp_neg]
    have h := (Real.exp_pos (φ p)).ne'
    field_simp
  rw [orbitCross,hy]
  have hz := (fiberZ_pos φ p).ne'
  refine Iff.trans ?_ (mul_eq_zero_iff_left hz)
  exact iff_of_eq (congrArg (fun z : ℝ => z = 0) (by ring))

theorem diagonalOn_iff (φ ψ : Field) (l : Filter (ℝ × ℝ)) :
    DiagonalOn φ ψ l ↔
      (∃ u : ℝ, ∀ᶠ q in l, ψ q = u) ∨
      ∃ u r : ℝ, 0 < r ∧ ∀ᶠ q in l, (ψ q-u)^2 + (q.1*Real.exp (-φ q))^2 = r^2 := by
  constructor
  · rintro ⟨a,b,c,d,hd,h⟩
    by_cases ha : a = 0
    · subst a
      have hn : b ≠ 0 ∧ c ≠ 0 := by simpa using hd
      refine Or.inl ⟨-d/c, ?_⟩
      filter_upwards [h] with q hq
      replace hq := (orbitCross_zero_iff _ _ _ _ _ _ _).mp hq
      simp only [zero_mul,add_zero,zero_add] at hq
      have hk := (mul_eq_zero.mp hq).resolve_left hn.1
      apply (eq_div_iff hn.2).mpr
      linear_combination hk
    by_cases hc : c = 0
    · subst c
      have hn : d ≠ 0 := fun h => hd (by rw [h]; ring)
      refine Or.inl ⟨-b/a, ?_⟩
      filter_upwards [h] with q hq
      replace hq := (orbitCross_zero_iff _ _ _ _ _ _ _).mp hq
      simp only [zero_mul,mul_zero,add_zero,zero_add] at hq
      have hk := (mul_eq_zero.mp hq).resolve_right hn
      apply (eq_div_iff ha).mpr
      linear_combination hk
    have hne : b/a ≠ d/c := fun he => hd (by
      have hk := (div_eq_div_iff ha hc).mp he
      linear_combination -hk)
    refine Or.inr ⟨-(b/a+d/c)/2, |(b/a-d/c)/2|,
      abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero), ?_⟩
    filter_upwards [h] with q hq
    replace hq := (orbitCross_zero_iff _ _ _ _ _ _ _).mp hq
    have hA : b+a*ψ q = a*(ψ q+b/a) := by rw [mul_add,mul_div_cancel₀ _ ha,add_comm]
    have hB : d+c*ψ q = c*(ψ q+d/c) := by rw [mul_add,mul_div_cancel₀ _ hc,add_comm]
    rw [hA,hB] at hq
    have he : (q.1*Real.exp (-φ q))^2 + (ψ q+b/a)*(ψ q+d/c) = 0 := by
      apply (mul_eq_zero_iff_left (mul_ne_zero ha hc)).mp
      linear_combination hq
    rw [sq_abs]
    linear_combination he
  · rintro (⟨u,h⟩ | ⟨u,r,hr,h⟩)
    · refine ⟨1,-u,0,1,by simp,?_⟩
      filter_upwards [h] with q hq
      simp [orbitCross,hq]
    · refine ⟨1,-u-r,1,-u+r,by linarith,?_⟩
      filter_upwards [h] with q hq
      rw [orbitCross_zero_iff]
      linear_combination hq

#print axioms DiagonalOn
#print axioms orbitCross_zero_iff
#print axioms diagonalOn_iff

end ADM.Gowdy.Cross
