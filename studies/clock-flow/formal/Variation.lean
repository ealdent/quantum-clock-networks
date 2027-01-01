import ClockFlow.IntegralControl

/-! Near equality controls all bounded continuous tests, with no
smoothness or oscillation cost on the observed function. -/
noncomputable section
namespace ClockFlow.Interval
open Real MeasureTheory
variable {s a b : ℝ}

namespace Reading
variable (L : Reading a b)

theorem reserve_le (hs : 0 < s) (p : L.Gap s) :
    reserve s a b (L.center s) ≤ shortfall s a b := by
  rw [complete s a b (L.center s)]
  have z := L.right
  have n := L.valid hs p
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left n (by nlinarith)) (sq_nonneg _)

def fluxWeight (s : ℝ) :=
  s*b*(sinh s+L.center s*cosh s)*(cosh s+L.center s*sinh s)

theorem variation (hs : 0 < s) (p : L.Gap s) (k : Field)
    (hk : ∀ y ∈ Set.Icc (0:ℝ) 1, |k y| ≤ 1) :
    let R := partner s (L.center s)
    |L.ν (R*R*k) - L.fluxWeight s * ∫ x in (0:ℝ)..1, k x| ≤
      √(shortfall s a b)*((1+s)*cosh s) := by
  dsimp only
  have bound (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      |timesD s (L.center s) (primitive k) k x| ≤ (1+s)*cosh s := by
    obtain ⟨u,v⟩ := shape_bounds hs (L.center_range hs) hx
    simp only [timesD,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hs]
    have a' := mul_le_mul u (primitive_small k hk hx) (abs_nonneg _) (cosh_pos s).le
    have b' := mul_le_mul v (hk x hx) (abs_nonneg _) (cosh_pos s).le
    linarith [mul_le_mul_of_nonneg_left a' hs.le]
  have q := L.weak_error hs p (primitive_jet k)
  have h := L.ceiling s (partner s (L.center s)*primitive k) _ bound
  have n := L.valid hs p
  have e := L.reserve_le hs p
  have d := q.trans ((mul_le_mul_of_nonneg_left h n).trans
    (mul_le_mul_of_nonneg_right e (sq_nonneg _)))
  have x : L.residual s (L.center s) (primitive k) k =
      L.ν (partner s (L.center s)*partner s (L.center s)*k) -
      L.fluxWeight s * ∫ x in (0:ℝ)..1, k x := by
    simp [residual,primitive,fluxWeight]
    ring
  rw [← x]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs,mul_pow,sq_sqrt (n.trans e)]; exact d)

end Reading
end ClockFlow.Interval
