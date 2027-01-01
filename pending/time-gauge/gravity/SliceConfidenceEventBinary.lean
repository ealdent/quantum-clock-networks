import SliceMeanConfidence

/-! # Two-state tests for calibrated clocks -/
noncomputable section
namespace ADM.Slice.Confidence.Event
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v x y : E} {B c δ ε T a C s t : ℝ}

/-- Accept the first input with this effect, and the second with its complement. -/
structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  effect : Op E
  self : IsSelfAdjoint effect
  bounds : ∀ x, 0 ≤ (⟪x,effect x⟫_ℂ).re ∧ (⟪x,effect x⟫_ℂ).re ≤ ‖x‖^2

namespace Test
variable (D : Test E)

def accept (x : E) := (⟪x,D.effect x⟫_ℂ).re

/-- The ordinary finite POVM of the binary test. -/
def detector : Detector Bool E where
  value i := if i then 0 else 1
  effect i := if i then D.effect else 1 - D.effect
  total := by rw [Fintype.sum_bool]; simp
  positive := by
    rintro (_|_) z
    · change 0 ≤ (⟪z,(1-D.effect) z⟫_ℂ).re
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,
        Complex.sub_re,show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
      exact sub_nonneg.mpr (D.bounds z).2
    · exact (D.bounds z).1
  self := by
    rintro (_|_)
    · exact (show IsSelfAdjoint (1 : Op E) from star_one _).sub D.self
    · exact D.self

/-- Centering the effect produces a contraction. -/
private theorem reflect_le (z : E) : ‖(1 - (D.effect+D.effect)) z‖ ≤ ‖z‖ := by
  have h := D.detector.event_sq_le {true} z
  rw [Detector.event,Finset.sum_singleton] at h
  change ‖D.effect z‖^2 ≤ (⟪z,D.effect z⟫_ℂ).re at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.add_apply, norm_sub_sq (𝕜 := ℂ),inner_add_right,
    ← two_smul ℝ (D.effect z), norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change ‖z‖^2 - 2*(⟪z,D.effect z⟫_ℂ + ⟪z,D.effect z⟫_ℂ).re +
    (2*‖D.effect z‖)^2 ≤ _
  rw [Complex.add_re]
  nlinarith only [h]

omit [CompleteSpace E] in
private theorem perpendicular (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - ⟪y,x⟫_ℂ • y‖ = Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ), norm_smul,
    hx,hy,mul_one,inner_smul_right,norm_inner_symm (𝕜 := ℂ) y x]
  change Real.sqrt (1^2 - 2*(⟪y,x⟫_ℂ * ⟪x,y⟫_ℂ).re + ‖⟪x,y⟫_ℂ‖^2) = _
  rw [← inner_conj_symm y x, mul_comm (conj ⟪x,y⟫_ℂ), Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  congr 1
  ring

/-- Binary discrimination bound for pure inputs. The inequality uses only
the two input vectors, so the test can be chosen separately for each pair. -/
theorem distinguish (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    D.accept x - D.accept y ≤ Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  let R := 1 - (D.effect + D.effect)
  have hid : ⟪y,R y⟫_ℂ - ⟪x,R x⟫_ℂ =
      ⟪y,R (y - ⟪x,y⟫_ℂ • x)⟫_ℂ - ⟪x - ⟪y,x⟫_ℂ • y,R x⟫_ℂ := by
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,inner_smul_left,
      inner_conj_symm]
    abel
  let r := Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2)
  have hp : ‖y - ⟪x,y⟫_ℂ • x‖ = r := by
    rw [perpendicular hy hx,norm_inner_symm (𝕜 := ℂ) y x]
  have h : (⟪y,R y⟫_ℂ - ⟪x,R x⟫_ℂ).re ≤ r + r := by
    rw [hid]
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    refine add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_)
    · rw [hy,one_mul,← hp]
      exact D.reflect_le _
    · rw [perpendicular hx hy]
      exact (mul_le_mul_of_nonneg_left (D.reflect_le x) (Real.sqrt_nonneg _)).trans_eq
        (by rw [hx,mul_one])
  have hR (z : E) : (⟪z,R z⟫_ℂ).re = ‖z‖^2 - (D.accept z + D.accept z) := by
    rw [show R = 1-(D.effect+D.effect) from rfl,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.add_apply,inner_sub_right,
      inner_add_right,Complex.sub_re,Complex.add_re]
    exact congrArg (fun w => w-(D.accept z+D.accept z)) (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  rw [Complex.sub_re,hR,hR,hx,hy] at h
  change D.accept x - D.accept y ≤ r
  linarith only [h]

/-- The prior weights the two times equally. Individual errors may differ. -/
theorem overlap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : 1 - D.accept x + D.accept y ≤ 2*ε) :
    ‖⟪x,y⟫_ℂ‖^2 + (max 0 (1-2*ε))^2 ≤ 1 := by
  have hn : 0 ≤ 1 - ‖⟪x,y⟫_ℂ‖^2 := by
    have hxy := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [hx,hy,mul_one] at hxy
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) hxy 2)
  have he : max 0 (1-2*ε) ≤ Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) :=
    max_le (Real.sqrt_nonneg _) ((by linarith only [h] : 1-2*ε ≤ D.accept x - D.accept y).trans
      (D.distinguish hx hy))
  have hp := pow_le_pow_left₀ (le_max_left _ _) he 2
  rw [Real.sq_sqrt hn] at hp
  linarith only [hp]

#print axioms distinguish
#print axioms overlap
end Test
end ADM.Slice.Confidence.Event
