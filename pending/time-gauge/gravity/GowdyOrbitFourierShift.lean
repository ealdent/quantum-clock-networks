import GowdyOrbitFourierComplete

/-! # Exact action of rigid translation on the two real Cauchy coordinates -/
noncomputable section
namespace ADM.Gowdy.OrbitFourier
open Real Cauchy UV
set_option maxHeartbeats 660000
variable {u v : ℝ → ℝ}

private theorem integral_shift (pu : Function.Periodic u (2*π)) (δ : ℝ) :
    (∫ x in 0..2*π, u (x+δ)) = ∫ x in 0..2*π, u x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π)]
  simpa only [zero_add] using pu.intervalIntegral_add_eq δ 0

theorem mean_shift (hu : Continuous u) (pu : Function.Periodic u (2*π)) (δ c : ℝ) :
    mean (fun x => u (x + δ) + c) = mean u + c := by
  have hs : Continuous (fun x => u (x + δ)) := by fun_prop
  unfold mean
  rw [intervalIntegral.integral_add (hs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_shift pu,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,add_div,mul_div_cancel_left₀ _ two_pi_pos.ne']

private theorem test_periodic (θ : ℕ → ℝ) (i : ℕ) : Function.Periodic (test θ i) (2*π) := by
  intro x
  simp only [test,Back.harmonic,mul_add,add_right_comm _ _ (θ i),cos_add_nat_mul_two_pi]

private theorem test_cont (θ : ℕ → ℝ) (i : ℕ) : Continuous (test θ i) := by
  unfold test Back.harmonic
  fun_prop

private theorem test_shift (θ : ℕ → ℝ) (i : ℕ) (δ x : ℝ) :
    test θ i (x - δ) =
      cos (freq i * δ - θ i) * test (fun _ => 0) i x +
      sin (freq i * δ - θ i) * test (fun _ => -(π/2)) i x := by
  simp only [test,Back.harmonic,Nat.cast_add,Nat.cast_one,add_zero,
    ←sub_eq_add_neg,cos_sub_pi_div_two,freq]
  rw [show ((i:ℝ) + 1) * (x - δ) + θ i =
      ((i:ℝ) + 1)*x - (((i:ℝ) + 1)*δ - θ i) by ring,cos_sub]
  ring

private theorem fourier_shift (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (θ : ℕ → ℝ) (i : ℕ) (δ c : ℝ) :
    Cauchy.fourier θ (fun x => u (x+δ) + c) i =
      cos (freq i * δ - θ i) * (coordinates u).1 i +
      sin (freq i * δ - θ i) * (coordinates u).2 i := by
  have ht := test_cont θ i
  have hs : Continuous (fun x => u (x + δ)) := by fun_prop
  have hz : (∫ x in 0..2*π, test θ i x) = 0 :=
    Back.harmonic_integral (Nat.succ_pos i) (θ i) _
  have he := integral_shift (u := fun x => test θ i (x - δ) * u x)
    (((test_periodic θ i).sub_const δ).mul pu) δ
  simp only [add_sub_cancel_right] at he
  rw [Cauchy.fourier]
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add ((ht.mul hs).intervalIntegrable _ _)
      ((ht.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,hz,zero_mul,add_zero,he]
  simp_rw [test_shift θ i δ,add_mul,mul_assoc]
  rw [intervalIntegral.integral_add
    ((continuous_const.mul ((test_cont _ i).mul hu)).intervalIntegrable _ _)
    ((continuous_const.mul ((test_cont _ i).mul hu)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

/-- A positive displacement of the argument gives the clockwise rotation of
the ordered cosine and sine coordinates. A constant adds no nonzero mode. -/
theorem coordinates_shift (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (δ c : ℝ) (i : ℕ) :
    (coordinates (fun x => u (x+δ)+c)).1 i =
      cos (freq i * δ) * (coordinates u).1 i + sin (freq i * δ) * (coordinates u).2 i ∧
    (coordinates (fun x => u (x+δ)+c)).2 i =
      -sin (freq i * δ) * (coordinates u).1 i + cos (freq i * δ) * (coordinates u).2 i := by
  constructor
  · simpa only [sub_zero] using fourier_shift hu pu (fun _ => 0) i δ c
  · simpa only [sub_neg_eq_add,cos_add_pi_div_two,sin_add_pi_div_two] using
      fourier_shift hu pu (fun _ => -(π/2)) i δ c

#print axioms mean_shift
#print axioms coordinates_shift

end ADM.Gowdy.OrbitFourier
