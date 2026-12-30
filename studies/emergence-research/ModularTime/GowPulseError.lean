import ModularTime.GowPulse

noncomputable section
namespace ModularTime.Gowdy.Metric
open Set Filter Real
open scoped Topology
set_option maxHeartbeats 900000

variable {q r e l : ℝ}

theorem quadratic (p : 0 < l) (h : |q-r| ≤ e) :
    |q^2-r^2| ≤ l*r^2+(1+1/l)*e^2 := by
  have w : (q-r)^2 ≤ e^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have d : 0 ≤ 1+1/l := by positivity
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left w d))
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (l*r+q-r),mul_nonneg p.le (sq_nonneg (q-r))]
  · field_simp
    nlinarith only [sq_nonneg (l*r-(q-r))]

theorem power_comparison {x y z : ℕ → ℝ} {X Y Z : ℝ}
    (f : HasSum (fun n => x n^2) X) (g : HasSum (fun n => y n^2) Y)
    (h : HasSum (fun n => z n^2) Z) (p : 0 < l) (d : ∀ n, |x n-y n| ≤ z n) :
    |X-Y| ≤ l*Y+(1+1/l)*Z := by
  apply le_of_tendsto_of_tendsto (f.sub g).tendsto_sum_nat.abs
    ((g.mul_left l).add (h.mul_left (1+1/l))).tendsto_sum_nat
  exact Eventually.of_forall fun _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => quadratic p (d i))

def cap (C δ : ℝ) (n : ℕ) := C*|δ|/((n:ℝ)+1)

theorem cap_sum (C δ : ℝ) : HasSum (fun n => cap C δ n^2)
    (C^2*|δ|^2*(π^2/6)) := by
  convert inverse_power.mul_left (C^2*|δ|^2) using 1
  funext n
  unfold cap
  rw [div_pow,mul_pow]
  ring

def density (t : ℝ) := π/(32*t^2)
def envelope (t C d : ℝ) :=
  √d*((π-d)/(32*t^2))+(d+√d)*C^2*(π^2/6)+d/(32*t^2)

theorem envelope_zero (t C : ℝ) : envelope t C 0=0 := by simp [envelope]

theorem envelope_continuous (t C : ℝ) : Continuous (envelope t C) := by
  unfold envelope
  fun_prop

theorem window {x : ℕ → ℝ} {X C δ t : ℝ}
    (f : HasSum (fun n => x n^2) X) (a : δ ≠ 0) (h : |δ| ≤ π)
    (d : ∀ i, |x i-amplitude t δ i| ≤ cap C δ i) :
    |X/|δ|-density t| ≤ envelope t C |δ| := by
  have q := abs_pos.mpr a
  have b := Real.sqrt_pos.mpr q
  have e := power_comparison f (amplitude_power t h) (cap_sum C δ) b d
  have z : |X/|δ|-(π-|δ|)/(32*t^2)| ≤
      √|δ| *((π-|δ|)/(32*t^2))+(|δ|+√|δ|)*C^2*(π^2/6) := by
    rw [div_sub' q.ne',abs_div,abs_of_pos q]
    apply le_trans _ ((div_le_div_of_nonneg_right e q.le).trans_eq ?_)
    · rw [mul_div_assoc']
    · have j : (1+1/√|δ|)*|δ|=|δ|+√|δ| := by
        field_simp
        nlinarith only [Real.sq_sqrt q.le]
      rw [show (1+1/√|δ|)*(C^2*|δ|^2*(π^2/6))=
        (1+1/√|δ|)*|δ| *(C^2*|δ| *(π^2/6)) by ring,j]
      field_simp
  unfold density envelope
  have j : 0 ≤ |δ|/(32*t^2) := by positivity
  rw [abs_le] at z ⊢
  simp only [sub_div] at z ⊢
  constructor <;> linarith only [z,j]

theorem short_limit {w : ℝ → ℝ} {s t C : ℝ}
    (h : ∀ᶠ u in 𝓝[≠] s, |w u-density t| ≤ envelope t C |u-s|) :
    Tendsto w (𝓝[≠] s) (𝓝 (density t)) := by
  have l := ((envelope_continuous t C).comp
    (continuous_id.sub (continuous_const (y:=s))).abs).continuousAt (x:=s)
  have d : Tendsto (fun u => envelope t C |u-s|) (𝓝[≠] s) (𝓝 0) := by
    simpa [Function.comp_def,envelope_zero] using l.continuousWithinAt
      (s:=({s}:Set ℝ)ᶜ) |>.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h d
end ModularTime.Gowdy.Metric

