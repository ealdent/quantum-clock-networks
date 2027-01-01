import ModularTime.AreaReadCircle

/-! A weighted integral test for any list of field states and any
measurement. States can have unequal norms on a conditional fiber. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {q : ℝ → ℝ}

theorem weighted_square {b : ℝ → ℝ} (hb : Continuous b)
    (hq : Continuous q) (hp : ∀ t, 0 < q t)
    (hc : 0 < ∫ t, 1/q t ∂circle) :
    (∫ t, b t ∂circle)^2 ≤ (∫ t, 1/q t ∂circle) * ∫ t, q t * b t^2 ∂circle := by
  let a := ∫ t, b t ∂circle
  let c := ∫ t, 1/q t ∂circle
  have hi := circle_int (hq.mul (hb.pow 2))
  have hj : Integrable (fun t => 1/q t) circle := circle_int (continuous_const.div hq (fun t => (hp t).ne') :
    Continuous (fun t => 1/q t))
  have h : (∫ t, 2*a*c * b t ∂circle) ≤
      ∫ t, c^2 * (q t*b t^2) + a^2 * (1/q t) ∂circle := by
    apply integral_mono ((circle_int hb).const_mul _) ((hi.const_mul _).add (hj.const_mul _))
    intro t
    change 2*a*c*b t ≤ c^2*(q t*b t^2) + a^2*(1/q t)
    have h0 := hp t
    field_simp
    nlinarith only [sq_nonneg (a-c*q t*b t)]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  change 2*a*c*a ≤ c^2 * (∫ t, q t*b t^2 ∂circle) + a^2*c at h
  change a^2 ≤ c * ∫ t, q t*b t^2 ∂circle
  exact le_of_mul_le_mul_left (by linarith only [h]) (show 0 < c from hc)

variable {n : ℕ}

def row (v : Fin n → E) (i : Fin n) (t : ℝ) :=
  ∑ j, harmonic ((i.val:ℤ)-j.val) t • v j

omit [CompleteSpace E] in
theorem row_cont (v : Fin n → E) (i : Fin n) : Continuous (row v i) :=
  continuous_finset_sum _ fun _ _ => (harmonic_cont _).smul continuous_const

theorem row_mean (v : Fin n → E) (i : Fin n) :
    (∫ t, row v i t ∂circle) = v i := by
  unfold row
  rw [integral_finset_sum _ (fun j _ => circle_int ((harmonic_cont _).smul continuous_const))]
  simp_rw [integral_smul_const,harmonic_mean]
  rw [sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  have hh : (i.val:ℤ)-j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
    (show i.val ≠ j.val from fun he => h (Fin.ext he.symm)))
  simp [hh]

def success (v : Fin n → Fin n → E) : ℝ := ∑ i, ‖v i i‖^2

def spectrum (v : Fin n → Fin n → E) (t : ℝ) : ℝ :=
  ∑ i, ‖row (v i) i t‖^2

omit [CompleteSpace E] in
theorem spectrum_cont (v : Fin n → Fin n → E) : Continuous (spectrum v) :=
  continuous_finset_sum _ fun _ _ => (row_cont _ _).norm.pow _

theorem success_test (v : Fin n → Fin n → E) (hq : Continuous q)
    (hp : ∀ t, 0 < q t) (hc : 0 < ∫ t, 1/q t ∂circle) :
    success v ≤ (∫ t, 1/q t ∂circle) * ∫ t, q t * spectrum v t ∂circle := by
  simp only [success,spectrum,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ =>
    circle_int (hq.mul ((row_cont _ _).norm.pow _))),Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hn := norm_integral_le_integral_norm (μ := circle) (row (v i) i)
  rw [row_mean] at hn
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (weighted_square (row_cont _ _).norm hq hp hc)

end ModularTime.Gowdy.HistoryReader.Read
