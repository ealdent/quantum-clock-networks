import ClockFlow.Reference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Sharp deflection of a ball path between two returns to the unit sphere.
The formula includes both zero strength and complete sign reversal. -/
noncomputable section
namespace ClockFlow.Transport
open Real Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {z v : ℝ → E} {m : ℝ}

def bend (m : ℝ) := π-√(π^2-m^2)

theorem BallPath.budget (p : BallPath z v m) (l : ‖z 0‖ = 1) (r : ‖z 1‖ = 1) :
    π^2 ≤ m^2+(π-arccos (inner ℝ (z 0) (z 1)))^2 := by
  let n := arccos (inner ℝ (z 0) (-z 1))
  have hn : n = π-arccos (inner ℝ (z 0) (z 1)) := by
    dsimp [n]
    rw [inner_neg_right,arccos_neg]
  rw [← hn]
  rcases (arccos_le_pi (inner ℝ (z 0) (-z 1))).eq_or_lt with h|h
  · change n = π at h
    rw [h]
    linarith [sq_nonneg m]
  have e : ‖-z 1‖ = 1 := by rw [norm_neg,r]
  have w : |inner ℝ (z 0) (-z 1)| ≤ 1 := by
    simpa [l,r] using abs_real_inner_le_norm (z 0) (-z 1)
  obtain ⟨y,u,k,a,b⟩ := bridge l e (cos_arccos (abs_le.mp w).1 (abs_le.mp w).2)
    (arccos_nonneg _) h
  have t := p.angle k le_rfl le_rfl zero_lt_one
  rw [b,a,inner_neg_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,r,l,
    one_pow,arccos_neg_one,arccos_one,sub_zero,abs_of_pos pi_pos,sub_zero,mul_one] at t
  exact (pow_le_pow_left₀ pi_pos.le t 2).trans_eq (sq_sqrt (by positivity))

theorem BallPath.deflection (p : BallPath z v m) (l : ‖z 0‖ = 1) (r : ‖z 1‖ = 1) :
    arccos (inner ℝ (z 0) (z 1)) ≤ bend m := by
  unfold bend
  rw [le_sub_comm,sqrt_le_iff]
  exact ⟨sub_nonneg.mpr (arccos_le_pi _),by linarith [p.budget l r]⟩

theorem bend_quadratic (m : ℝ) : bend m ≤ m^2/π := by
  rw [le_div_iff₀ pi_pos]
  unfold bend
  have h : √(π^2-m^2) ≤ π := sqrt_le_iff.mpr ⟨pi_pos.le,by linarith [sq_nonneg m]⟩
  rcases le_total 0 (π^2-m^2) with p|p
  · nlinarith [sq_sqrt p,sqrt_nonneg (π^2-m^2)]
  · nlinarith [mul_nonneg pi_pos.le (sqrt_nonneg (π^2-m^2))]

theorem chord {a b : E} (l : ‖a‖ = 1) (r : ‖b‖ = 1) :
    ‖b-a‖ ≤ arccos (inner ℝ a b) := by
  have w : |inner ℝ a b| ≤ 1 := by simpa [l,r] using abs_real_inner_le_norm a b
  let x := arccos (inner ℝ a b) / 2
  have t := cos_two_mul' x
  rw [show 2*x = arccos (inner ℝ a b) by dsimp [x]; ring,
    cos_arccos (abs_le.mp w).1 (abs_le.mp w).2] at t
  apply (sq_le_sq₀ (norm_nonneg _) (arccos_nonneg _)).mp
  rw [norm_sub_sq_real,l,r,real_inner_comm]
  have k := Real.sin_sq_le_sq (x := x)
  have e := cos_sq_add_sin_sq x
  dsimp [x] at *
  nlinarith

theorem BallPath.endpoint (p : BallPath z v m) (l : ‖z 0‖ = 1) (r : ‖z 1‖ = 1) :
    ‖z 1-z 0‖ ≤ m^2/π :=
  (chord l r).trans ((p.deflection l r).trans (bend_quadratic _))

end ClockFlow.Transport
