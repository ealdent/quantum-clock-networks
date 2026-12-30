import ModularTime.WeightedPoly

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

theorem harmonic (k : ℕ) (x : ℝ) : |sin (k*x)| ≤ (k:ℝ)*|sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one,add_mul,one_mul,sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem tangent (l : 0 ≤ x) (h : x ≤ π) : x*cos x ≤ sin x := by
  rcases l.eq_or_lt with r|r
  · simp [← r]
  have v := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
    ⟨le_rfl,pi_pos.le⟩ ⟨l,h⟩ r (hasDerivAt_sin x)
  rw [slope_def_field,sin_zero,sub_zero,sub_zero,le_div_iff₀ r] at v
  rwa [mul_comm]

theorem params (a : 0 ≤ y) (b : y < 1) :
    ∃ θ w : ℝ, 2*√y ≤ θ ∧ θ ≤ π*√y ∧ cos θ = 1-2*y ∧ |sin θ| ≤ 2*√y ∧
      √y ≤ w ∧ w*sin θ = 2*y ∧ w^2 = y/(1-y) := by
  let t := arcsin (√y)
  have g : 0 ≤ t := arcsin_nonneg.mpr (sqrt_nonneg _)
  have h : t ≤ π/2 := arcsin_le_pi_div_two _
  have e : sin t = √y := sin_arcsin (by linarith [sqrt_nonneg y])
    ((sqrt_le_iff).mpr ⟨by norm_num,by simpa using b.le⟩)
  have r : cos t = √(1-y) := by unfold t;rw [cos_arcsin,sq_sqrt a]
  have p : 0 < cos t := r.symm ▸ sqrt_pos.mpr (sub_pos.mpr b)
  refine ⟨2*t,√y/cos t,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← e];exact mul_le_mul_of_nonneg_left (sin_le g) (by norm_num)
  · have u := mul_le_sin g h
    rw [e] at u
    have j := pi_pos
    field_simp at u
    linarith
  · rw [cos_two_mul,cos_sq',e,sq_sqrt a];ring
  · rw [sin_two_mul,e,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  · exact (le_div_iff₀ p).mpr (mul_le_of_le_one_right (sqrt_nonneg _) (cos_le_one _))
  · rw [sin_two_mul,e]
    calc
      _ = 2*(√y)^2 := by field_simp
      _ = _ := by rw [sq_sqrt a]
  rw [div_pow,r,sq_sqrt a,sq_sqrt (sub_nonneg.mpr b.le)]

end Joint

end Bandwidth

end ModularTime.Krylov
end
