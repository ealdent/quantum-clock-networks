import MovingGaugeSmear

/-! # A bounded response test on two Fourier blocks

The two fields can live in any real Hilbert space. The first field
has small scaled high frequencies. Its derivative has a nonzero
limiting scaled energy, while the second derivative contributes only
a vanishing error on the shorter scale. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def denom (a b : E) : ℝ := 1 + ‖a‖^2 + ‖b‖^2

omit [InnerProductSpace ℝ E] in
theorem denom_pos (a b : E) : 0 < denom a b := by
  unfold denom
  positivity

def probe (a b : E) : ℝ := ⟪a,b⟫_ℝ / denom a b

def slope (a b u v : E) : ℝ :=
  (⟪a,v⟫_ℝ + ⟪u,b⟫_ℝ) / denom a b -
    (2 * probe a b) * ((⟪a,u⟫_ℝ + ⟪b,v⟫_ℝ) / denom a b)

theorem probe_bound (a b : E) : |probe a b| ≤ 1 / 2 := by
  rw [probe,abs_div,abs_of_pos (denom_pos _ _)]
  apply (div_le_iff₀ (denom_pos _ _)).mpr
  unfold denom
  nlinarith [abs_real_inner_le_norm a b,sq_nonneg (‖a‖-‖b‖)]

private theorem inner_bound (a b u v : E) :
    |(⟪a,v⟫_ℝ + ⟪u,b⟫_ℝ) / denom a b| ≤ (‖u‖ + ‖v‖) / 2 := by
  rw [abs_div,abs_of_pos (denom_pos _ _)]
  apply (div_le_iff₀ (denom_pos _ _)).mpr
  have ha : 2 * ‖a‖ ≤ denom a b := by
    unfold denom
    nlinarith [sq_nonneg (‖a‖ - 1),sq_nonneg ‖b‖]
  have hb : 2 * ‖b‖ ≤ denom a b := by
    unfold denom
    nlinarith [sq_nonneg (‖b‖ - 1),sq_nonneg ‖a‖]
  refine (abs_add_le _ _).trans ?_
  linarith only [abs_real_inner_le_norm a v,abs_real_inner_le_norm u b,
    mul_le_mul_of_nonneg_right ha (norm_nonneg v),mul_le_mul_of_nonneg_right hb (norm_nonneg u)]

theorem slope_bound (a b u v : E) : |slope a b u v| ≤ ‖u‖ + ‖v‖ := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),real_inner_comm v b]
  have hp : 2 * |probe a b| ≤ 1 := by linarith [probe_bound a b]
  refine (add_le_add (inner_bound a b u v)
    (mul_le_mul hp (inner_bound a b v u) (abs_nonneg _) zero_le_one)).trans ?_
  linarith

theorem acceleration_bound (a b c : E) : |slope a b b c| ≤ 1 + ‖c‖ := by
  have he : slope a b b c = (‖b‖^2 / denom a b - 2 * probe a b ^ 2)
      + slope a b 0 c := by
    rw [slope,slope,real_inner_self_eq_norm_sq,inner_zero_right,inner_zero_left]
    unfold probe
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h₁ : 0 ≤ ‖b‖^2 / denom a b := div_nonneg (sq_nonneg _) (denom_pos _ _).le
    have h₂ : ‖b‖^2 / denom a b ≤ 1 := by
      rw [div_le_iff₀ (denom_pos _ _)]
      unfold denom
      nlinarith [sq_nonneg ‖a‖]
    have h₃ := abs_le.mp (probe_bound a b)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (probe a b)]
  · simpa only [norm_zero,zero_add] using slope_bound a b 0 c

theorem has_probe {a b : ℝ → E} {u v : E} {t : ℝ}
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun h => probe (a h) (b h)) (slope (a t) (b t) u v) t := by
  have hh := ((hasDerivAt_const t (1:ℝ)).add ha.norm_sq).add hb.norm_sq
  have hd := (ha.inner ℝ hb).div hh (denom_pos (a t) (b t)).ne'
  convert hd using 1
  unfold slope probe denom
  have hn : 0 < 1 + ‖a t‖^2 + ‖b t‖^2 := denom_pos _ _
  dsimp
  field_simp
  ring

theorem slope_linear (a b : E) (u v : E) (t : ℝ) :
    slope a b (t • u) (t • v) = t * slope a b u v := by
  simp only [slope,real_inner_smul_left,real_inner_smul_right]
  ring

theorem has_scaled {a b : ℝ → E} {u v : E} {t δ : ℝ}
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun h => δ * probe (a h) (b h))
      (slope (a t) (b t) (δ • u) (δ • v)) t := by
  rw [slope_linear]
  exact (has_probe ha hb).const_mul δ

private theorem inner_limit {a b : ℕ → E} {B : ℝ}
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0))
    (hb : Tendsto (fun n => ‖b n‖) atTop (𝓝 B)) :
    Tendsto (fun n => ⟪a n,b n⟫_ℝ) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => abs_real_inner_le_norm (a n) (b n))
    (by simpa using ha.mul hb)

theorem slope_limit {a b c : ℕ → E} {B : ℝ}
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0))
    (hb : Tendsto (fun n => ‖b n‖) atTop (𝓝 B))
    (hc : Tendsto (fun n => ‖c n‖) atTop (𝓝 0)) :
    Tendsto (fun n => slope (a n) (b n) (b n) (c n)) atTop
      (𝓝 (B^2 / (1+B^2))) := by
  have hd : Tendsto (fun n => denom (a n) (b n)) atTop (𝓝 (1 + B^2)) := by
    simpa [denom] using ((tendsto_const_nhds (x:=(1:ℝ))).add (ha.pow 2)).add (hb.pow 2)
  have he : 1 + B^2 ≠ 0 := by positivity
  have hab := inner_limit ha hb
  have hcb := inner_limit hc hb
  have hac := inner_limit ha hc
  simp only [slope,probe,real_inner_self_eq_norm_sq,real_inner_comm (c _) (b _)]
  simpa using ((hac.add (hb.pow 2)).div hd he).sub
    (((hab.div hd he).const_mul 2).mul ((hab.add hcb).div hd he))

#print axioms probe_bound
#print axioms slope_bound
#print axioms acceleration_bound
#print axioms has_scaled
#print axioms slope_limit
end ADM.MovingGauge.Horizontal
