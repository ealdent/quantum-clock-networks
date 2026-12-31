import SliceFrozen
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Differentiating a commuting tangent in a noncommutative algebra -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

/-- Only commutation of the two jets at t. Nearby points on the curve
need not commute. -/
theorem exp_tangent (hd : HasDerivAt Z V t) (hc : Commute (Z t) V) :
    HasDerivAt (fun s => NormedSpace.exp ℝ (Z s)) (NormedSpace.exp ℝ (Z t) * V) t := by
  let R := fun s : ℝ => Z t + (s-t) • V
  have hR : HasDerivAt R V t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const V).const_add (Z t)
  have he : R t = Z t := by simp [R]
  have ha := (NormedSpace.exp_analytic (𝕂:=ℝ) (Z t)).differentiableAt.hasFDerivAt
  have hb := ha
  rw [← he] at hb
  have hf := hb.comp_hasDerivAt t hR
  rw [he] at hf
  refine (ha.comp_hasDerivAt t hd).congr_deriv (hf.unique ?_)
  have h := ((hasDerivAt_exp_smul_const V (t-t)).scomp (h:=fun s => s-t) t
    ((hasDerivAt_id' t).sub_const t)).const_mul (NormedSpace.exp ℝ (Z t))
  have hh : (NormedSpace.exp ℝ ∘ R) =
      fun s => NormedSpace.exp ℝ (Z t) * NormedSpace.exp ℝ ((s-t) • V) :=
    funext fun s => NormedSpace.exp_add_of_commute (hc.smul_right (s-t))
  rw [hh]
  simpa only [Function.comp_def,sub_self,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,one_smul] using h
#print axioms exp_tangent

end ADM.Slice
