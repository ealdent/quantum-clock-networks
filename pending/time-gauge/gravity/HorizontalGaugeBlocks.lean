import HorizontalGaugeProbe

/-! # The high frequency test and its directional derivative -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the transported label Y with material velocity D, the two blocks
are a = R^(r+3) P_R Y and b = R^(r+1/2) P_R D.  The factor δ = R^(-5/2)
makes the derivative of the first block exactly b. -/
structure Blocks (Ω E : Type) where
  δ : ℕ → ℝ
  scale : ∀ j, 0 < δ j ∧ δ j ≤ 1
  small : Tendsto δ atTop (𝓝 0)
  a : ℕ → Ω → E
  b : ℕ → Ω → E
  c : ℕ → Ω → E
  gate : Ω → ℝ
  gateRate : Ω → ℝ
  unit : ∀ z, 0 < gate z ∧ gate z ≤ 1

namespace Blocks
variable (d : Blocks Ω E)

def test (j : ℕ) (z : Ω) : ℝ := d.δ j * (d.gate z * probe (d.a j z) (d.b j z))

/-- u and v are the two derivatives multiplied by δ. The cutoff
derivative w has no scaling. -/
def variation (j : ℕ) (z : Ω) (u v : E) (w : ℝ) : ℝ :=
  d.gate z * slope (d.a j z) (d.b j z) u v + d.δ j * (w * probe (d.a j z) (d.b j z))

def response (j : ℕ) (z : Ω) : ℝ :=
  d.variation j z (d.b j z) (d.c j z) (d.gateRate z)

def limitValue (B : Ω → ℝ) (z : Ω) : ℝ := d.gate z * (B z ^ 2 / (1 + B z ^ 2))

def Regular (B : Ω → ℝ) (z : Ω) : Prop :=
  0 < B z ∧ Tendsto (fun j => ‖d.a j z‖) atTop (𝓝 0) ∧
  Tendsto (fun j => ‖d.b j z‖) atTop (𝓝 (B z)) ∧
  Tendsto (fun j => ‖d.c j z‖) atTop (𝓝 0)

def Control (C : ℝ) (z : Ω) : Prop :=
  |d.gateRate z| ≤ C ∧ ∀ j, d.gate z * ‖d.c j z‖ ≤ C

theorem test_small (j : ℕ) (z : Ω) : |d.test j z| ≤ d.δ j / 2 := by
  rw [test,abs_mul,abs_of_pos (d.scale j).1,abs_mul,abs_of_pos (d.unit z).1,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by
    simpa using mul_le_mul (d.unit z).2 (probe_bound (d.a j z) (d.b j z)) (abs_nonneg _)
      zero_le_one) (d.scale j).1.le

theorem variation_bound (j : ℕ) (z : Ω) (u v : E) (w : ℝ) :
    |d.variation j z u v w| ≤ ‖u‖ + ‖v‖ + d.δ j * |w| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (d.scale j).1,abs_of_pos (d.unit z).1]
  apply add_le_add
  · simpa using mul_le_mul (d.unit z).2 (slope_bound (d.a j z) (d.b j z) u v)
      (abs_nonneg _) zero_le_one
  · exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) ((probe_bound _ _).trans (by norm_num)))
      (d.scale j).1.le

theorem response_bound {C : ℝ} {z : Ω} (h : d.Control C z) (j : ℕ) :
    |d.response j z| ≤ 1 + C + C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (d.scale j).1,abs_of_pos (d.unit z).1]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (acceleration_bound _ _ _) (d.unit z).1.le).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add (d.unit z).2 (h.2 j)
  · exact (mul_le_of_le_one_left (by positivity) (d.scale j).2).trans
      ((mul_le_of_le_one_right (abs_nonneg _) ((probe_bound _ _).trans (by norm_num))).trans h.1)

theorem has_variation {z : Ω} {j : ℕ} {A B : ℝ → E} {G : ℝ → ℝ}
    {u v : E} {w : ℝ} (ha : A 0 = d.a j z) (hb : B 0 = d.b j z)
    (hg : G 0 = d.gate z) (hu : HasDerivAt A u 0) (hv : HasDerivAt B v 0)
    (hw : HasDerivAt G w 0) :
    HasDerivAt (fun t => d.δ j * (G t * probe (A t) (B t)))
      (d.variation j z (d.δ j • u) (d.δ j • v) w) 0 := by
  convert (hw.mul (has_probe hu hv)).const_mul (d.δ j) using 1
  rw [variation,slope_linear,ha,hb,hg]
  ring

theorem variation_zero {z : Ω} {u v : ℕ → E} (w : ℝ)
    (hu : Tendsto (fun j => ‖u j‖) atTop (𝓝 0))
    (hv : Tendsto (fun j => ‖v j‖) atTop (𝓝 0)) :
    Tendsto (fun j => d.variation j z (u j) (v j) w) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => d.variation_bound j z (u j) (v j) w)
    (by simpa using (hu.add hv).add (d.small.mul_const |w|))

omit [InnerProductSpace ℝ E] in
theorem positive {B : Ω → ℝ} {z : Ω} (h : d.Regular B z) : 0 < d.limitValue B z :=
  mul_pos (d.unit z).1 (div_pos (sq_pos_of_pos h.1) (by positivity))

theorem response_limit {B : Ω → ℝ} {z : Ω} (h : d.Regular B z) :
    Tendsto (fun j => d.response j z) atTop (𝓝 (d.limitValue B z)) := by
  have hr := slope_limit h.2.1 h.2.2.1 h.2.2.2
  have hw := d.variation_zero (z:=z) (u:=fun _ => 0) (v:=fun _ => 0)
    (d.gateRate z) (by simp) (by simp)
  simp only [variation,slope,inner_zero_right,inner_zero_left,add_zero,zero_div,
    mul_zero,sub_zero,zero_add] at hw
  simpa only [response,variation,limitValue,add_zero] using ((hr.const_mul (d.gate z)).add hw)

end Blocks
#print axioms Blocks.test_small
#print axioms Blocks.response_bound
#print axioms Blocks.has_variation
#print axioms Blocks.variation_zero
#print axioms Blocks.response_limit
end ADM.MovingGauge.Horizontal
