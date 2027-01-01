import GraphKinematicsLikelihood
import DiffJetDiffeomorphism

/-! # A chart speed from a Cameron-Martin correction

The estimate uses the genuine finite block comparison, then passes
through the moving cutoff. No likelihood regularity in time.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Gaussian
open MeasureTheory MovingGauge
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {γ : Measure E} [IsProbabilityMeasure γ] {j : H →L[ℝ] E}
    {J B C X : ℝ}

open scoped NNReal

omit [BorelSpace E] [SecondCountableTopology E] [BorelSpace H] in
private theorem homeo {K : E → H} (hj : ‖j‖ ≤ 1)
    (h : Small Set.univ K B B) (hb : B < 1) :
    ∃ T : E ≃ₜ E, ∀ x, T x = x+j (K x) := by
  let c : ℝ≥0 := ⟨B,h.nonneg⟩
  let A := ContinuousLinearEquiv.refl ℝ E
  let T x := x+j (K x)
  have ha : ApproximatesLinearOn T (A : E →L[ℝ] E) Set.univ c := by
    intro x _ y _
    change ‖x+j (K x) - (y+j (K y)) - (x-y)‖ ≤ B * ‖x-y‖
    rw [show x+j (K x) - (y+j (K y)) - (x-y) = j (K x-K y) by rw [map_sub]; abel]
    exact (j.le_of_opNorm_le hj _).trans (by rw [one_mul]; exact h.lip x trivial y trivial)
  have he : c < ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ := by
    change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    exact hb
  exact ⟨ha.toHomeomorph T (f':=A) (Or.inr he),fun _ => rfl⟩

def constant (J X : ℝ) := Real.sqrt (10+8*J)*X

private theorem num (hJ : 0 ≤ J) (hX : 0 ≤ X) (hB : 0 ≤ B)
    {N P : ℝ} (hp : P-1 ≤ 4*(B^2+B^2*J))
    (hn : N^2 ≤ 2*X^2*(P-1)+2*(X*B)^2) :
    N ≤ constant J X * B := by
  unfold constant
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [hn,mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*X^2 by positivity)]

theorem weighted {K : E → H} (g : Series γ j J) (hj : ‖j‖ ≤ 1) (hJ : 0 ≤ J)
    (h : Small Set.univ K B B) (hB : B^2 ≤ 1/2) (hT : B^2*J ≤ 1/2)
    {χ : E → ℝ} (hc : Measurable χ) (hX : 0 ≤ X) (hb : ∀ z, |χ z| ≤ X)
    (he : ∀ z z', |χ z-χ z'| ≤ X*‖z-z'‖)
    {x : Lp ℂ 2 γ} (hx : ∀ᵐ z ∂γ, x z = (χ z:ℂ)) :
    ∃ y : Lp ℂ 2 γ, ‖y-x‖ ≤ constant J X * B ∧
      ∀ (f : E → ℂ), Measurable f → ∀ w : Lp ℂ 2 γ, (∀ᵐ z ∂γ, w z = f z*y z) →
        ⟪y,w⟫_ℂ = ∫ z, ((χ z:ℂ)^2) * f (z+j (K z)) ∂γ := by
  obtain ⟨T,hT'⟩ := homeo hj h (by nlinarith)
  have ht : Measurable T := T.continuous.measurable
  letI : IsProbabilityMeasure (γ.map T) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have hsmall : B^2*J < 1 := by linarith
  have hd : Dual γ (γ.map T) (price B (B^2*J)) := by
    have hv := g.dual h hsmall
    rw [imageLaw,Measure.restrict_univ,← show ⇑T = fun x => x+j (K x) from funext hT'] at hv
    exact hv
  have hp := price_pos B hsmall
  have he' (z : E) : |χ (T.symm z) - χ z| ≤ X*B := by
    refine (he _ _).trans (mul_le_mul_of_nonneg_left ?_ hX)
    rw [norm_sub_rev]
    have hv : z - T.symm z = j (K (T.symm z)) := by
      rw [←add_sub_cancel_left (T.symm z) (j (K (T.symm z))),←hT',T.apply_symm_apply]
    rw [hv]
    exact (j.le_of_opNorm_le hj _).trans (by rw [one_mul]; exact h.bound _ trivial)
  obtain ⟨y,hy,hn⟩ := distance hd hp hx (hc.comp T.symm.continuous.measurable)
    (fun z => hb (T.symm z)) he'
  refine ⟨y,num hJ hX h.nonneg (price_small hB hT (by positivity)) hn,?_⟩
  intro f hf w hw
  have hu := view ht T.symm.continuous.measurable
    (show Function.LeftInverse T.symm T from T.symm_apply_apply)
    hc (hd.ac hp.le) hy hf hw
  simpa only [hT'] using hu

end Gaussian
#print axioms Gaussian.weighted
end ADM.GraphKinematics
