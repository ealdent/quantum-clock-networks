import TorusGravitonTight
import TorusGravitonFidelity
import TorusGravitonOverlap

/-! # Uniform quantitative suppression of the matrix cutoff and nonlinear errors -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

variable {n : ℕ} {C M : ℝ}

/-- Uniform bound for the off-diagonal generator in a finite frequency range. -/
def velocityBound (s c a : ℝ) := 4 * |scale s c| * exp (3*a)

theorem B_upper (s c : ℝ) (hi : siteFreq i ≤ 4 * (n:ℝ)^5) (ht : |t| ≤ a) :
    |B (gain s c i) t| ≤ velocityBound s c a * n^5 := by
  have hx := abs_le.mp ht
  have h1 : |exp t - exp (-3*t)| ≤ 2 * exp (3*a) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),two_mul]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
  change |scale s c * siteFreq i / 2 * (exp t - exp (-3*t))| ≤ _
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (siteFreq_pos i),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 := mul_le_mul_of_nonneg_left hi (abs_nonneg (scale s c))
  refine (mul_le_mul (div_le_div_of_nonneg_right h2 (by norm_num : (0:ℝ) ≤ 2))
    h1 (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold velocityBound
  ring

def lossBound (T C M r : ℝ) (n : ℕ) :=
  4 * (T * (((n:ℝ)+1)^2 * (C*((n:ℝ)+1)^2*(1/2:ℝ)^n) +
    4 * (M*(n:ℝ)^5) * ((n:ℝ)+1)^2 * r^n))

theorem loss_rapid (T C M : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (d : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^d * lossBound T C M r n) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one (d+4)
    (by norm_num : |(1/2:ℝ)| < 1)
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one (d+7)
    (show |r| < 1 by rwa [abs_of_nonneg hr])
  have h3 : Tendsto (fun n : ℕ => 1 + (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).inv_tendsto_atTop.const_add 1

  have hh := (((h1.mul (h3.pow 4)).const_mul C).add
    ((h2.mul (h3.pow 2)).const_mul (4*M))).const_mul (4*T)
  simp only [zero_mul,mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [lossBound,pow_add]
  field_simp

theorem loss_small (T C M : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, lossBound T C M r n ≤ (1 / (n:ℝ)^p)^2 := by
  filter_upwards [eventually_gt_atTop 0,
    (loss_rapid T C M hr hr' (p*2)).eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_pow,one_pow,← pow_mul]
  exact (le_div_iff₀' (by positivity)).mpr hh.le

#print axioms B_upper
#print axioms loss_rapid
#print axioms loss_small

end ADM.Quantum.Osgood.Pair
