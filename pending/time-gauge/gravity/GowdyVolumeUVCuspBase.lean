import GowdyVolumeUVReverseStart
import GowdyVolumeUVProfile
import GowdyVolumeUVParseval
import GowdyVolumeUVSurvive

/-! # Every oscillator contributes to the vacuum survival probability -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {k a b A σ : ℝ}

def survival (k a b : ℝ) : ℝ := ‖⟪Ω,tower k a b Ω⟫_ℂ‖^2

def freqScale (k : ℝ) : ℝ := 8*Real.pi/k

theorem freq_ne (hk : k ≠ 0) : freqScale k ≠ 0 :=
  div_ne_zero (by positivity) hk

theorem freq_eq (k : ℝ) (n : ℕ) :
    omega k n = freqScale k * ((n:ℝ)+1) := by
  unfold omega freqScale
  ring

theorem survival_product (hk : k ≠ 0) (b : ℝ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1+yieldAt (freqScale k) b n)⁻¹)
      atTop (𝓝 (survival k 0 b)) := by
  have hw := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (tower_tendsto k 0 b Ω)
  refine (hw.norm.pow 2).congr fun N => ?_
  change ‖⟪Ω,cutoff ground (dressed k 0 b) N Ω⟫_ℂ‖^2 = _
  rw [finite_overlap hk,norm_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro n _
  rw [norm_mul,phase_norm,one_mul,Pair.vac,norm_inv,inv_pow,freq_eq,yieldAt]
  congr 1
  linarith only [(solve (freqScale k * ((n:ℝ)+1)) 0).det b]

theorem yield_rate (hk : k ≠ 0) (hs : |σ| = 1) :
    Tendsto (fun m : ℕ => (m:ℝ) * ∑' n, yieldAt (freqScale k) (σ/m) n)
      atTop (𝓝 (|k| / 32)) := by
  have hσ : σ ≠ 0 := abs_ne_zero.mp (hs.trans_ne one_ne_zero)
  have hh := yield_limit (freq_ne hk) hs (profile_integral _ (mul_ne_zero (freq_ne hk) hσ))
  rw [abs_mul,hs,mul_one,freqScale,abs_div,abs_of_pos (by positivity : 0 < 8*Real.pi)] at hh
  convert hh using 2
  field_simp
  ring

#print axioms survival
#print axioms freqScale
#print axioms freq_ne
#print axioms freq_eq
#print axioms survival_product
#print axioms yield_rate

end ADM.Gowdy.VolumeUV
