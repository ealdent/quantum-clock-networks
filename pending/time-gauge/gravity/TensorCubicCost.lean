import TensorCubicProjection
import TensorCubicEnvelope

/-! # One sequence of physical channels already has harmonic cost -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

variable (T : Triple)

def strength (c : ℝ) := 2*hubble c ^ 6 / T.prod^3

theorem strength_pos (hc : c ≠ 0) : 0 < strength T c := by
  have := Complex.ofReal_ne_zero.mp (rate_ne hc)
  have := T.prod_pos
  unfold strength
  positivity

theorem scaled_cost (c : ℝ) (n : ℕ) (v w : ℂ) :
    N n * ‖v * multiplier c (T.dilate n) * w‖^2 =
    (‖v‖^2 / N n^4)*strength T c * (‖w‖/N n^2)^2 := by
  rw [norm_mul,norm_mul,mul_pow,mul_pow,multiplier_sq,T.dilate_prod,strength]
  have := N_pos n
  have := T.prod_pos
  field_simp

theorem sharp_cost (hc : c ≠ 0) (v : ℂ) (t : ℝ) :
    Tendsto (fun n => N n * ‖response c (T.dilate n) ((N n:ℂ)^2*v) t‖^2)
      atTop (𝓝 (‖v‖^2 * strength T c * (envelope T c t)^2)) := by
  refine (((weight_limit T hc t).pow 2).const_mul (‖v‖^2 * strength T c)).congr ?_
  intro n
  rw [response,scaled_cost,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (N_pos _)]
  have := N_pos n
  field_simp

theorem harmonic {f : ℕ → ℝ} {l : ℝ} (hl : 0 < l)
    (h : ∀ᶠ n in atTop, l ≤ N n * f n) : ¬ Summable f := by
  intro hf
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually (hf.div_const l) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change 1 / N n ≤ f n / l
  rw [div_le_div_iff₀ (N_pos _) hl,one_mul,mul_comm (f n)]
  exact hn

theorem obstruction (hc : c ≠ 0) {v w : ℕ → ℂ} {d L : ℝ} {f : ℕ → ℝ}
    (hd : 0 < d) (hv : ∀ n, d ≤ ‖v n‖^2 / N n^4) (hL : 0 < L)
    (hf : Tendsto f atTop (𝓝 L)) (hw : ∀ n, f n ≤ ‖w n‖/N n^2) :
    ¬ Summable (fun n => ‖v n * multiplier c (T.dilate n) * w n‖^2) := by
  have hs := strength_pos T hc
  apply harmonic (show 0 < d * strength T c * (L/2)^2 by positivity)
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self hL))] with n hn
  rw [scaled_cost]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hv n) hs.le)
    (pow_le_pow_left₀ (by positivity) (hn.le.trans (hw n)) 2) (sq_nonneg _)
    (mul_nonneg (hd.le.trans (hv n)) hs.le)

#print axioms scaled_cost
#print axioms sharp_cost
#print axioms harmonic
#print axioms obstruction

end ADM.Quantum.HJ.TensorCubic
