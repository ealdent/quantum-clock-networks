import ModularTime.AreaReadRange

/-! From the finite-block Gram test to a bound affine in the
conditional oscillator price. No pointwise cap on that price. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1300000

variable {a b s : ℝ} {p : ℝ → ℝ}

theorem integrate_test (hp : Continuous p) (hu : (∫ t, p t ∂circle) = 1)
    (hm : (∫ t, t^2*p t ∂circle) ≤ s^2) (hb : 0 < b) :
    (∫ t, 1 / quad b t ∂circle) * (∫ t, quad b t*p t ∂circle) ≤
      (b^2+s^2) * mean b := by
  rw [show (fun t => 1/quad b t) = profile b from rfl,profile_area hb,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mean_pos hb).le
  simp only [quad,add_mul]
  rw [integral_add ((circle_int hp).const_mul _)
    (circle_int ((continuous_id'.pow _).mul hp)),integral_const_mul,hu,mul_one]
  exact add_le_add_left hm _

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {v : Fin n → Fin n → E}

theorem decision_test (hb : 0 < b) (hu : (∫ t, spectrum v t ∂circle) = 1)
    (hm : (∫ t, t^2*spectrum v t ∂circle) ≤ s^2) :
    success v ≤ (b^2+s^2) * mean b := by
  have hg : 0 < ∫ t, 1/quad b t ∂circle :=
    (profile_area hb).symm ▸ mean_pos hb
  exact (success_test v (quad_cont b) (quad_pos hb) hg).trans
    (integrate_test (spectrum_cont v) hu hm hb)

theorem decision_tangent (ha : 0 < a) (hs : 0 < s)
    (hu : (∫ t, spectrum v t ∂circle) = 1)
    (hm : (∫ t, t^2*spectrum v t ∂circle) ≤ s^2) :
    success v ≤ tangent a s :=
  (decision_test (mul_pos ha (div_pos hs (width_pos ha))) hu hm).trans
    (test_tangent ha hs)

def blur (n : ℕ) := √(π^2/(2*n))

theorem blur_pos (n : ℕ) [NeZero n] : 0 < blur n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold blur
  positivity

variable {α : Type*} [MeasurableSpace α] [NeZero n]

theorem orbit_bound (P : Fiber α) (h : OrbitGram P.μ P.f v) (ha : 0 < a) :
    success v ≤ tangent a (P.energy/4 + blur n) := by
  letI := P.probability
  have hs := blur_pos n
  have he := P.energy_nonneg
  refine decision_tangent ha (by positivity) h.mass ?_
  refine (h.second P.phase P.moment.1).trans ?_
  have hb : blur n ^ 2 = π^2/(2*n) := sq_sqrt (by positivity)
  nlinarith only [P.moment.2,hb,mul_nonneg he hs.le]

theorem small_bound {x : ℝ} (hx : 0 < x) : (x^2+x^2) * mean x ≤ x := by
  unfold mean
  have h := arctan_lt_pi_div_two (π/x)
  field_simp
  linarith only [h]

theorem orbit_linear (P : Fiber α) (h : OrbitGram P.μ P.f v) :
    success v ≤ P.energy/4 + blur n := by
  letI := P.probability
  have hs := blur_pos n
  have he := P.energy_nonneg
  have hp : 0 < P.energy/4+blur n := by positivity
  refine (decision_test hp h.mass ?_).trans (small_bound hp)
  refine (h.second P.phase P.moment.1).trans ?_
  have hb : blur n ^ 2 = π^2/(2*n) := sq_sqrt (by positivity)
  nlinarith only [P.moment.2,hb,mul_nonneg he hs.le]

end ModularTime.Gowdy.HistoryReader.Read
