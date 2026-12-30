import ColouredCubicThreshold

/-! # Relativistic frequencies compared with the discrete dyadic levels -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def omega (m : ℝ) (k : Label) : ℝ :=
  Real.sqrt (m^2 + ∑ i, (k i : ℝ)^2)

def energy (m : ℝ) (p : Pair) : ℝ := omega m p.1 + omega m p.2 + omega m (last p)

theorem omega_pos {m : ℝ} (hm : 0 < m) (k : Label) : 0 < omega m k := by
  unfold omega
  positivity

theorem energy_pos {m : ℝ} (hm : 0 < m) (p : Pair) : 0 < energy m p :=
  add_pos (add_pos (omega_pos hm _) (omega_pos hm _)) (omega_pos hm _)

theorem omega_lo {m : ℝ} (_hm : 0 < m) (k : Label) :
    min m 1 * (2:ℝ)^level k ≤ omega m k := by
  cases e : level k with
  | zero =>
    rw [pow_zero,mul_one]
    refine (min_le_left _ _).trans (Real.le_sqrt_of_sq_le ?_)
    exact le_add_of_nonneg_right (by positivity)
  | succ n =>
    have h : ¬ level k ≤ n := by omega
    rw [level_le] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hb : (2:ℤ)^(n+1) ≤ |k i| := le_of_not_gt (fun e' => hi (abs_lt.mp e'))
    have hc : (2:ℝ)^(n+1) ≤ |(k i:ℝ)| := by exact_mod_cast hb
    have hi' : (k i:ℝ)^2 ≤ ∑ j, (k j:ℝ)^2 :=
      Finset.single_le_sum (f:=fun j => (k j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    calc
      _ ≤ (2:ℝ)^(n+1) := mul_le_of_le_one_left (by positivity) (min_le_right _ _)
      _ ≤ |(k i:ℝ)| := hc
      _ ≤ _ := Real.le_sqrt_of_sq_le (by
        rw [sq_abs]
        exact hi'.trans (le_add_of_nonneg_left (sq_nonneg _)))

theorem omega_hi {m : ℝ} (hm : 0 < m) (k : Label) :
    omega m k ≤ (m+4) * (2:ℝ)^level k := by
  have h (i : Fin 3) : (k i:ℝ)^2 ≤ ((2:ℝ)^(level k+1))^2 := by
    have b : |k i| < (2:ℤ)^(level k+1) := abs_lt.mpr ((level_le k _).mp le_rfl i)
    have u : |(k i:ℝ)| < (2:ℝ)^(level k+1) := by exact_mod_cast b
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u.le 2
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ (2:ℝ) (level k)] at b
  push_cast at b
  have hh : 1 ≤ (2:ℝ)^level k := one_le_pow₀ (by norm_num)
  have g : m^2 ≤ (m * (2:ℝ)^level k)^2 :=
    pow_le_pow_left₀ hm.le (le_mul_of_one_le_right hm.le hh) 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith only [g,b,show 0 ≤ m * ((2:ℝ)^level k)^2 by positivity,
      sq_nonneg ((2:ℝ)^level k)]⟩

theorem energy_lo {m : ℝ} (hm : 0 < m) (p : Pair) :
    min m 1 * (2:ℝ)^shell p ≤ energy m p := by
  have a := omega_pos hm p.1
  have b := omega_pos hm p.2
  have c := omega_pos hm (last p)
  have e : shell p = level p.1 ∨ shell p = level p.2 ∨ shell p = level (last p) := by
    unfold shell; omega
  unfold energy
  rcases e with h|h|h
  · rw [h]; exact (omega_lo hm _).trans (by linarith)
  · rw [h]; exact (omega_lo hm _).trans (by linarith)
  · rw [h]; exact (omega_lo hm _).trans (by linarith)

theorem energy_hi {m : ℝ} (hm : 0 < m) (p : Pair) :
    energy m p ≤ (3*(m+4)) * (2:ℝ)^shell p := by
  have u (k : Label) (h : level k ≤ shell p) : omega m k ≤ (m+4)*(2:ℝ)^shell p :=
    (omega_hi hm k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) h) (by positivity))
  obtain ⟨⟨i,j⟩,k⟩ := (shell_bounds p _).mp le_rfl
  unfold energy
  linarith only [u _ i,u _ j,u _ k]

#print axioms omega_lo
#print axioms omega_hi
#print axioms energy_lo
#print axioms energy_hi
end ADM.Quantum.HalfFock.ColouredCubic
