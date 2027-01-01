import ModularTime.AreaHeating
import ModularTime.AreaProxy

/-! Disturbance of the preparation cost in a reciprocal frame and
the trade between this disturbance and pointer uncertainty. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 950000

theorem axis_energy {V : Cov} (hv : V.phys) (c : ℝ) :
    V.P+V.Q ≤ 2*width c*((axis c).loss V+2) := by
  have hp := hv.1
  have hq : 0 < V.Q := by simpa [shiftedQ] using shifted_pos hv 0
  have he := hv.2
  unfold det at he
  have h : |2*V.R| ≤ V.P+V.Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [sq_nonneg (V.P-V.Q),he]
  have hc : |c| ≤ width c := by
    apply le_of_sq_le_sq _ (width_pos c).le
    rw [sq_abs,width_sq]
    linarith
  have hh : (width c - |c|)*(V.P+V.Q) ≤ (axis c).loss V + 2 := by
    have ha := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    rw [← abs_mul] at ha
    unfold loss axis form
    dsimp only
    linarith only [(abs_le.mp ha).1]
  have h1 : (width c + |c|)*(width c-|c|) = 1 := by
    rw [← sq_sub_sq,width_sq,sq_abs]
    ring
  calc
    _ = (width c+|c|)*((width c-|c|)*(V.P+V.Q)) := by rw [← mul_assoc,h1,one_mul]
    _ ≤ _ := mul_le_mul (by linarith only [hc]) hh
      (mul_nonneg (sub_nonneg.mpr hc) (by positivity)) (by have := width_pos c; positivity)

theorem axis_heat (s c : ℝ) (V : Cov) :
    ((axis c).loss (scale (exp s ^ 2) V) +
     (axis c).loss (scale (exp (-s) ^ 2) V))/2 - (axis c).loss V =
     2 * width c * sinh s ^ 2 * (V.P+V.Q) := by
  unfold axis loss form scale
  dsimp only
  rw [Real.sinh_eq,Real.exp_neg]
  field_simp
  ring

theorem axis_heat_le {V : Cov} (hv : V.phys) (s c : ℝ) :
    ((axis c).loss (scale (exp s ^ 2) V) +
     (axis c).loss (scale (exp (-s) ^ 2) V))/2 ≤
     (axis c).loss V + 4*width c ^ 2*sinh s ^ 2*((axis c).loss V+2) := by
  have := width_pos c
  linarith only [axis_heat s c V,mul_le_mul_of_nonneg_left (axis_energy hv c)
    (by positivity : 0 ≤ 2*width c*sinh s ^ 2)]

/-- The effective product Z can grow even for vanishing total heat.
Take the squared interaction strength proportional to Z/(m K). -/
theorem weak_scale {m K B : ℝ} (hm : 0 < m) (hk : 0 < K) (hb : 0 < B) :
    let Z := min (√(m*K)) (K*B)
    let u := Z/(m*K)
    0 < u ∧ m*u ≤ B ∧ u ≤ 1/Z ∧ 1/(m*K*u) = 1/Z := by
  intro Z u
  have hZ : 0 < Z := lt_min (by positivity) (by positivity)
  have hs : Z^2 ≤ m*K := by
    apply le_trans (pow_le_pow_left₀ hZ.le (min_le_left _ _) 2)
    exact (Real.sq_sqrt (by positivity)).le
  refine ⟨div_pos hZ (by positivity),?_,?_,?_⟩
  · unfold u
    field_simp
    linarith only [show Z ≤ K*B from min_le_right _ _]
  · unfold u
    rw [div_le_div_iff₀ (by positivity) hZ]
    linarith only [hs]
  · unfold u
    field_simp

end ModularTime.Gowdy.Cov
