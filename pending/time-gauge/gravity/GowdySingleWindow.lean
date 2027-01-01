import GowdySingleClassical

/-! # A uniform error constant for the genuine geometric spectral test

All sums are kept on the infinite set of unexcited modes. Their scalar
and pair coefficients have summable majorants on each compact window.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Renorm Set

theorem mean_cont (i : ℕ) : Continuous (fun z => ((intervalCost z).F i).mean) :=
  ((cost_components i).1.add (cost_components i).2.2).div_const 2

theorem pair_cont (i : ℕ) : Continuous (fun z => ((intervalCost z).F i).pair) := by
  obtain ⟨hx,hy,hp⟩ := cost_components i
  simp only [Form.pair,Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp ((hx.sub hp).div_const 2)).add
    ((Complex.continuous_ofReal.comp hy).mul continuous_const)

theorem ring_cont (i : ℕ) :
    Continuous (fun z => ringUncertainty ((intervalCost z).F i) ((intervalCost z).c i)) := by
  have hm := Complex.continuous_ofReal.comp (mean_cont i)
  have hu := Complex.continuous_ofReal.comp (subtraction_cont i)
  have hp := pair_cont i
  have hl (w : ℂ) : Continuous (fun z => Beam.linear ((intervalCost z).F i) w) :=
    (hm.mul continuous_const).add (hp.mul continuous_const)
  simp only [ringUncertainty,localUncertainty,siteEnergy_origin]
  exact ((((((hl _).smul continuous_const).add ((hl _).smul continuous_const)).norm).add
    (((continuous_const.mul (hm.sub hu)).smul continuous_const).add
      (hp.smul continuous_const)).norm).mul continuous_const).div_const _

theorem quiet_cont {K : Set Point} (S : Finset ℕ) {l d : ℝ} (hl : 0 < l)
    (h : ∀ z ∈ K, l ≤ z.1.val ∧ l ≤ z.2.val ∧ |elapsed z| ≤ d) :
    ContinuousOn (fun z => quietBound (intervalCost z) S) K := by
  let O := (S : Set ℕ)ᶜ
  have hc : ContinuousOn (fun z => ∑' i, quietScalar (intervalCost z) S i) K := by
    refine continuousOn_tsum (f:=fun i z => quietScalar (intervalCost z) S i)
      (fun i => ?_) ((summable_inv_sq (2 * |meanBound l| * d)).subtype O) (fun i z hz => ?_)
    · exact (continuous_const.mul
        (Complex.continuous_ofReal.comp ((mean_cont i).sub (subtraction_cont i)))).continuousOn
    obtain ⟨hs,ht,hL⟩ := h z hz
    have hu := integrated_mean_uniform (freq_ge i.val) hl hs hs ht
    change ‖quietScalar (intervalCost z) S i‖ ≤ _
    rw [quietScalar,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    change _ ≤ 2 * |meanBound l| * d / freq i.val ^ 2
    rw [show ‖(2:ℂ)‖ = 2 by norm_num,mul_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hu.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (le_abs_self _) hL (abs_nonneg _) (abs_nonneg _)
  have hp : ContinuousOn (fun z => ∑' i, ‖quietAmp (intervalCost z) S i‖^2) K := by
    refine continuousOn_tsum (f:=fun i z => ‖quietAmp (intervalCost z) S i‖^2)
      (fun i => ?_) ((summable_inv_sq (4*pairBound l d ^ 2)).subtype O) (fun i z hz => ?_)
    · exact ((continuous_const.mul (pair_cont i)).norm.pow 2).continuousOn
    obtain ⟨hs,ht,hL⟩ := h z hz
    have hu := integrated_pair_bound (freq_ge i.val) hl hs hs ht hL
    change ‖‖quietAmp (intervalCost z) S i‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),quietAmp,norm_mul,mul_pow]
    change _ ≤ 4*pairBound l d ^ 2 / freq i.val ^ 2
    rw [show ‖(2:ℂ)‖^2 = 4 by norm_num,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  exact hc.norm.add hp.sqrt

#print axioms ring_cont
#print axioms quiet_cont

end ADM.Gowdy.Single
