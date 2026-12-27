import Formal.ClockLampFramePhase

/-!
Optimize even over complete phase patterns with no restriction
to a time orbit. The upper bound uses only their second moments.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

namespace Pattern
variable (p : Pattern A I)

theorem gram (h : p.Complete) (u v : I → ℂ) :
    LampLimit.inner p.prob (fun i => pulse u (p.z i)) (fun i => pulse v (p.z i)) =
      overlapSum u v := by
  simp [p.evaluate,p.moment h,overlapSum]

theorem intensity (u : I → ℂ) :
    (p.toDraw.real (fun i => Complex.normSq (pulse u (p.z i))) : ℂ) =
      ∑ i, ∑ j, (u i * conj (u j)) * p.corr i j := by
  rw [← p.evaluate]
  simp only [LampLimit.inner,Complex.mul_conj,Draw.ofReal,Draw.avg]

theorem diff (u v : I → ℂ) :
    (p.toDraw.real (fun i => contrast u v (p.z i)) : ℂ) =
      ∑ i, ∑ j, delta u v i j * p.corr i j := by
  have g (x y : A → ℝ) : p.toDraw.real (fun i => x i-y i) = p.toDraw.real x - p.toDraw.real y := by
    simp [Draw.real,mul_sub,sum_sub_distrib]
  simp only [contrast,g,Complex.ofReal_sub,p.intensity,delta,sub_mul,sum_sub_distrib]

theorem norm (h : p.Complete) (u : I → ℂ) :
    energy p.prob (fun i => pulse u (p.z i)) = weight u := by
  have d := p.gram h u u
  simp only [LampLimit.inner,overlapSum,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_sum] at d
  exact Complex.ofReal_injective d

theorem limit (h : p.Complete) (u v : I → ℂ) (b : weight v = weight u) :
    p.gain u v ≤ edge u v := by
  have d := estimate _ _ _ (fun i => (p.positive i).le) (p.norm h u) ((p.norm h v).trans b)
  rw [p.gram h] at d
  exact d

theorem absolute (u v : I → ℂ) :
    |p.toDraw.real (fun i => contrast u v (p.z i))| ≤ 2*p.gain u v := by
  rw [gain,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_pos (p.positive i)]

end Pattern

end ClockNetwork.LampFrame
