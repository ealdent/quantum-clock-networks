import ModularTime.ArcEnvelope

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {x q : I → ℝ}

omit [DecidableEq I] in
theorem null_of_rotated (v : ℝ)
    (g : ∑ i, q i * cos (v-x i) = 0) (h : ∑ i, q i * sin (v-x i) = 0) :
    null x q := by
  have r : ∑ i, q i * cos (x i) = 0 := by
    calc
      _ = cos v * (∑ i, q i * cos (v-x i)) + sin v * (∑ i, q i * sin (v-x i)) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [cos_sub,sin_sub]
        linear_combination -q i * cos (x i) * sin_sq_add_cos_sq v
      _ = 0 := by rw [g,h];ring
  have s : ∑ i, q i * sin (x i) = 0 := by
    calc
      _ = sin v * (∑ i, q i * cos (v-x i)) - cos v * (∑ i, q i * sin (v-x i)) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [cos_sub,sin_sub]
        linear_combination -q i * sin (x i) * sin_sq_add_cos_sq v
      _ = 0 := by rw [g,h];ring
  unfold null
  apply Complex.ext
  · simpa [Complex.exp_mul_I,Complex.re_sum,← Complex.ofReal_cos,← Complex.ofReal_sin] using r
  simpa [Complex.exp_mul_I,Complex.im_sum,← Complex.ofReal_cos,← Complex.ofReal_sin] using s

namespace Arc
variable (P : Arc)

def threshold := (P.T^2-P.A)/P.T^2

theorem fraction : 0 < P.threshold ∧ P.threshold < 1 := by
  have t := sq_pos_of_pos P.Tpos
  unfold threshold
  have z := mul_pos P.radius (show 0 < cos P.θ by linarith [P.cosge])
  exact ⟨div_pos (by unfold A;linarith [P.root,sq_nonneg P.d,z]) t,
    (div_lt_one t).mpr (by linarith [P.Apos])⟩

omit [DecidableEq I] in
theorem cost (n : ∑ i, q i = 1) (u : null x q) :
    ∑ i, q i * P.slack (x i) = 2*P.T*mean x q - (∑ i, q i*x i^2) - P.A := by
  obtain ⟨v,h⟩ := null_phase u
  have m (i) : q i * P.slack (x i) =
      2*P.T*(q i*x i) - q i*x i^2 - P.A*q i + P.A*(q i*cos (x i)) + P.B*(q i*sin (x i)) :=
    by unfold slack;ring
  simp only [m,mean,sum_add_distrib,sum_sub_distrib,← mul_sum,n,h,v,mul_zero,mul_one,add_zero]

omit [DecidableEq I] in
theorem balance (n : ∑ i, q i = 1) (u : null x q) :
    (∑ i, q i * (P.T-x i)^2) + (∑ i, q i*P.slack (x i)) = P.T^2-P.A := by
  rw [P.cost n u,mean]
  have m (i) : q i * (P.T-x i)^2 = P.T^2*q i-2*P.T*(q i*x i)+q i*x i^2 := by ring
  simp only [m,sum_add_distrib,sum_sub_distrib,← mul_sum,n]
  ring

end Arc

end Bandwidth

end ModularTime.Krylov
end
