import ModularTime.AreaOrbit
import ModularTime.AreaJoint

/-! A canonical dilation tests the raw position-momentum correlation without
knowing a scale. A is the coefficient of the reciprocal-frequency term,
v the inverse area and κ distinguishes the two momentum references. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Cov
open scoped Topology
set_option maxHeartbeats 1100000

def rate (v u : ℝ) := √(1+v^2*u^2/4)
def coeff (κ v A u : ℝ) := (A - κ*v^3*u^2/(8*(rate v u)^2))/rate v u
def corr (κ v A u : ℝ) := u*coeff κ v A u
def bit (a : ℝ) := 1/2+6*a/(25+9*a^2)
def curve (κ v A u : ℝ) := bit (corr κ v A u)
def skew (κ v A u : ℝ) :=
  A*v^2/(4*rate v u*(1+rate v u)) + κ*v^3/(8*(rate v u)^3)
def twist (κ v A u : ℝ) :=
  (skew κ v A u + 9/25*A*(coeff κ v A u)^2)/(1+9/25*u^2*(coeff κ v A u)^2)
def cubic (κ v A : ℝ) := (A*v^2+κ*v^3)/8
def amp (κ v A u : ℝ) := coeff κ v A u/(1+9/25*u^2*(coeff κ v A u)^2)

theorem rate_pos (v u : ℝ) : 0 < rate v u := by unfold rate; positivity
theorem rate_sq (v u : ℝ) : rate v u ^ 2 = 1+v^2*u^2/4 := Real.sq_sqrt (by positivity)

/-- λ is a linear momentum shift. The squared reciprocal gain r cancels. -/
theorem raw (κ v t u r : ℝ) :
    let V := ref (rate v u) (κ * Design.shear (v*u));
    -(move r ((1/2-t)*v*u) V).R = corr κ v ((1/2-t)*v) u := by
  unfold move ref corr coeff Design.shear
  dsimp only
  rw [rate_sq,mul_pow]
  ring

theorem pointer (a : ℝ) :
    (1 - (-12*a/(25+9*a^2)))/2 = bit a ∧ bit a ∈ Icc (0:ℝ) 1 := by
  unfold bit
  have h : 0 < 25+9*a^2 := by positivity
  refine ⟨by ring,?_,?_⟩
  · field_simp
    nlinarith only [sq_nonneg (3*a+2)]
  · field_simp
    nlinarith only [sq_nonneg (3*a-2)]

theorem bit_slope {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b) :
    (b-a)/13 ≤ bit b - bit a := by
  have h₁ : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₂ : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h₃ : 1 ≥ a*b := by nlinarith only [h₁,h₂,sq_nonneg (a-b)]
  have h₄ : (25+9*a^2)*(25+9*b^2) ≤ 34*34 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h₅ : (25+9*a^2)*(25+9*b^2) ≤ 13*6*(25-9*a*b) := by linarith
  unfold bit
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hab)]

theorem expand (κ v A u : ℝ) : coeff κ v A u = A-u^2*skew κ v A u := by
  have hr := rate_pos v u
  have h : 1-1/rate v u = u^2*v^2/(4*rate v u*(1+rate v u)) := by
    field_simp
    linarith only [rate_sq v u]
  unfold coeff skew
  linear_combination (norm := (field_simp; ring)) -A*h

theorem read (κ v A u : ℝ) :
    curve κ v A u = 1/2 + 6/25*u*amp κ v A u ∧
    amp κ v A u = A-u^2*twist κ v A u := by
  constructor
  · unfold curve bit corr amp
    field_simp
  · unfold amp twist
    field_simp
    linarith only [expand κ v A u]

theorem limits (κ v A : ℝ) :
    Tendsto (coeff κ v A) (𝓝 0) (𝓝 A) ∧
    Tendsto (skew κ v A) (𝓝 0) (𝓝 (cubic κ v A)) ∧
    Tendsto (twist κ v A) (𝓝 0) (𝓝 (cubic κ v A + 9/25*A^3)) := by
  have hc : Continuous (coeff κ v A) := by unfold coeff rate; fun_prop (disch:=intro x; positivity)
  have hs : Continuous (skew κ v A) := by unfold skew rate; fun_prop (disch:=intro x; positivity)
  have ht : Continuous (twist κ v A) := by unfold twist; fun_prop (disch:=intro x; positivity)
  have h0 : rate v 0 = 1 := by simp [rate]
  have hx : coeff κ v A 0 = A := by simp [coeff,h0]
  have hy : skew κ v A 0 = cubic κ v A := by unfold skew cubic;rw [h0];ring
  have hz : twist κ v A 0 = cubic κ v A+9/25*A^3 := by unfold twist;rw [hx,hy]; ring
  exact ⟨by simpa only [hx] using hc.tendsto 0, by simpa only [hy] using hs.tendsto 0,
    by simpa only [hz] using ht.tendsto 0⟩

end ModularTime.Gowdy.Dilation
