import GowdyCauchyGradient

/-!
# Actual constraint-satisfying approximations of any real Fourier data

Keep the first N sine/cosine pairs and take zero canonical momentum
on the observed slice. This is one convenient witness. The later
divergence argument accommodates arbitrary admissible momenta.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real Filter Finset
set_option maxHeartbeats 810000

def tone (z : UV.Paired) (i : ℕ) (x : ℝ) :=
  z.1 i * test (fun _ => 0) i x + z.2 i * test (fun _ => -(π/2)) i x

def truncated (z : UV.Paired) (N : ℕ) : Data where
  g x := ∑ i ∈ range N, tone z i x
  p _ := 0
  g2 := by
    apply ContDiff.sum
    intro i _
    unfold tone test Back.harmonic
    fun_prop
  p1 := contDiff_const

theorem test_shift (θ : UV.Tower) (i : ℕ) (x : ℝ) : test θ i (x+2*π) = test θ i x := by
  unfold test Back.harmonic
  rw [mul_add,add_right_comm,Real.cos_add_nat_mul_two_pi]

theorem truncated_circle (z : UV.Paired) (N : ℕ) : (truncated z N).Circle := by
  refine ⟨fun x => ?_,fun _ => rfl⟩
  simp only [truncated,tone,test_shift]

theorem truncated_zero (z : UV.Paired) (N : ℕ) : (truncated z N).momentum = 0 := by
  simp [Data.momentum,truncated]

theorem truncated_develop (z : UV.Paired) (N : ℕ) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Development (truncated z N) t c ((truncated z N).solution t) ((truncated z N).gamma t c) :=
  Data.develop (truncated_circle z N) (truncated_zero z N) ht c

theorem tone_integral (θ : UV.Tower) (z : UV.Paired) (n i : ℕ) :
    (∫ x in 0..2*π, test θ n x * tone z i x) =
      if n = i then z.1 i * cos (θ n) + z.2 i * cos (θ n + π/2) else 0 := by
  have h (α : ℝ) : Continuous (fun x => z.1 i * (test θ n x * test (fun _ => α) i x)) :=
    continuous_const.mul ((test_continuous θ n).mul (test_continuous _ _))
  have k : Continuous (fun x => z.2 i * (test θ n x * test (fun _ => -(π/2)) i x)) :=
    continuous_const.mul ((test_continuous θ n).mul (test_continuous _ _))
  have e (x : ℝ) : test θ n x * tone z i x =
      z.1 i * (test θ n x * test (fun _ => 0) i x) +
      z.2 i * (test θ n x * test (fun _ => -(π/2)) i x) := by
    unfold tone
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((h 0).intervalIntegrable _ _) (k.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  split_ifs with hn
  · subst i
    have hc (a : ℝ) : (∫ x in 0..2*π, test θ n x * test (fun _ => a) n x) = cos (θ n - a) :=
      Back.harmonic_same (Nat.succ_pos n) _ _
    simp only [hc,sub_zero,sub_neg_eq_add]
  · have hc (a : ℝ) : (∫ x in 0..2*π, test θ n x * test (fun _ => a) i x) = 0 :=
      Back.harmonic_orthogonal (Nat.succ_ne_succ.mpr hn) _ _ _ _
    simp only [hc,mul_zero,add_zero]

theorem truncated_fourier (θ : UV.Tower) (z : UV.Paired) {n N : ℕ} (h : n < N) :
    fourier θ (truncated z N).g n = z.1 n * cos (θ n) + z.2 n * cos (θ n+π/2) := by
  simp only [fourier,truncated,mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [tone_integral]
    simp [h]
  · intro i _
    have hc : Continuous (tone z i) := by unfold tone test Back.harmonic; fun_prop
    exact ((test_continuous θ n).mul hc).intervalIntegrable _ _

theorem truncated_coordinates (z : UV.Paired) {n N : ℕ} (h : n < N) :
    (coordinates (truncated z N).g).1 n = z.1 n ∧ (coordinates (truncated z N).g).2 n = z.2 n := by
  simp [coordinates,truncated_fourier _ _ h,Real.cos_neg,Real.cos_pi_div_two]

theorem truncated_approximates (z : UV.Paired) : Approximates (truncated z) z := by
  intro n
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with N hN
    exact (truncated_coordinates z hN).1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with N hN
    exact (truncated_coordinates z hN).2.symm

#print axioms test_shift
#print axioms truncated_circle
#print axioms truncated_zero
#print axioms truncated_develop
#print axioms tone_integral
#print axioms truncated_fourier
#print axioms truncated_coordinates
#print axioms truncated_approximates
end ADM.Gowdy.Cauchy
