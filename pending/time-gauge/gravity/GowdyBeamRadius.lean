import GowdyBeamScale

/-! # Bounds for the inverse-propagated Weyl displacements -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def stretch (t : Time) := Real.sqrt (2*(1+excess 1 (min 1 t.val)))

theorem size_bound (M : Step) (v : Label) :
    size (Label.transfer M.adj v) ≤ (M.position+M.velocity)*size v := by
  have he (x y : ℝ) : (M.d*x-M.b*y)^2 + (M.a*y-M.c*x)^2 ≤
      (M.position+M.velocity)*(x^2+y^2) := by
    unfold Step.position Step.velocity
    linarith [sq_nonneg (M.d*y+M.b*x),sq_nonneg (M.a*x+M.c*y)]
  simp only [size,Label.transfer,Step.adj,Step.top,Step.bot]
  linarith [he v.q v.p,he v.r v.s]

theorem freq_one (i : ℕ) : 1 ≤ freq i := by simp [freq]

theorem radius_le (t : Time) (i : ℕ) (v : Label) :
    radius t i v ≤ stretch t * Real.sqrt (size v) := by
  let d := min 1 t.val
  have hd : 0 < d := lt_min zero_lt_one t.property
  have he : excess (freq i) d ≤ excess 1 d := by
    unfold excess
    have hs := freq_one i
    gcongr
  have hm : (matrix t i).position + (matrix t i).velocity ≤ 2*(1 + excess 1 d) := by
    have hp : (matrix t i).position ≤ 1+excess (freq i) d :=
      (rows_upper (freq_pos i) zero_lt_one t.property).1
    have hv : (matrix t i).velocity ≤ 1+excess (freq i) d :=
      (rows_upper (freq_pos i) zero_lt_one t.property).2
    linarith
  rw [radius,stretch,←Real.sqrt_mul (by unfold excess; positivity)]
  exact Real.sqrt_le_sqrt ((size_bound _ _).trans (mul_le_mul_of_nonneg_right hm (size_nonneg _)))

def scaleProbe (h : ℝ) (i : ℕ) (v : Label) :=
  scale (Real.sqrt (freq i) / R h) v

def smallProbe (h : ℝ) (i : ℕ) (v : Label) :=
  scale (Real.sqrt (freq i) / (R h * wave h)) v

theorem radius_scale_le (t : Time) (i : ℕ) (v : Label) {c : ℝ} (hc : 0 ≤ c) :
    radius t i (scale c v) ≤ c * (stretch t * Real.sqrt (size v)) := by
  apply (radius_le t i _).trans
  rw [size_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]
  exact le_of_eq (by ring)

theorem root_le (i : ℕ) {h : ℝ} (hi : freq i ≤ wave h) :
    Real.sqrt (freq i) ≤ wave h := by
  rw [Real.sqrt_le_iff]
  exact ⟨(wave_pos h).le,hi.trans (by nlinarith [wave_gt h])⟩

theorem radius_small (t : Time) {h : ℝ} (hh : 0 < h) (i : ℕ) (v : Label)
    (hi : freq i ≤ wave h) :
    radius t i (smallProbe h i v) ≤ (1/R h) * (stretch t * Real.sqrt (size v)) := by
  have hp := R_pos hh
  have hk := wave_pos h
  apply (radius_scale_le t i _ (div_nonneg (Real.sqrt_nonneg _) (by positivity))).trans
  have hs : 0 ≤ stretch t := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm (R h)]
  exact mul_le_mul_of_nonneg_right (root_le i hi) hp.le

theorem radius_large (t : Time) {h : ℝ} (hh : 0 < h) (i : ℕ) (v : Label)
    (hi : freq i ≤ wave h) :
    radius t i (scaleProbe h i v) ≤ (wave h^2/R h) * (stretch t * Real.sqrt (size v)) := by
  have hp := R_pos hh
  apply (radius_scale_le t i _ (div_nonneg (Real.sqrt_nonneg _) hp.le)).trans
  have hs : 0 ≤ stretch t := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((root_le i hi).trans (by nlinarith [wave_gt h])) hp.le) (by positivity)

theorem tends {A : ℝ} (ha : 0 < A) {u : ℝ → ℝ} (hu : ∀ᶠ h in small, 0 ≤ u h)
    (C : ℝ) (hb : ∀ᶠ h in small, mass A h * u h ≤ wave h^2/R h*C) :
    Tendsto u small (𝓝 0) := by
  have h0 : Tendsto (fun h => wave h^2/(R h * mass A h)*C) small (𝓝 0) := by
    simpa using (precision ha).mul_const C
  refine squeeze_zero' hu ?_ h0
  filter_upwards [hb,mass_pos ha] with h he hw
  rw [div_mul_eq_div_div,div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm]
  exact he

#print axioms radius_small
#print axioms radius_large
#print axioms tends

end ADM.Gowdy.Beam
