import TorusGravitonMeter

/-! # The physical phase meter has vanishing variance after frequency rescaling -/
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

variable {n : ℕ}

def phaseSignal (s c : ℝ) (n : ℕ) (t : ℝ) :=
  ((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, siteFreq i * (v (gain s c i) t).im

def rotatedValue (s c : ℝ) (n : ℕ) (t : ℝ) (i : Site) :=
  factor n i * v (gain s c i) t

theorem signal_eq (s c t : ℝ) (hn : 0 < n) :
    phaseSignal s c n t = amplifier n * (mean (wedge n) (rotatedValue s c n t)).re := by
  rw [mean,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,
    mul_left_comm,Finset.mul_sum,phaseSignal]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rotatedValue,factor,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  simp only [Complex.neg_re,Complex.I_re,Complex.ofReal_im,Complex.neg_im,Complex.I_im,
    Complex.ofReal_re,neg_zero,zero_mul,mul_zero,sub_zero,zero_add,neg_mul,one_mul,
    zero_sub,neg_neg]
  rw [← mul_assoc,mul_div_cancel₀ _ (amp_pos hn).ne']

theorem rotated_error (hi : i ∈ wedge n)
    (h : ‖down i n x - v (gain s c i) t • x‖ ≤ ε) :
    ‖rotated n i x - rotatedValue s c n t i • x‖ ≤ ε := by
  rw [rotated,rotatedValue,ContinuousLinearMap.smul_apply,mul_smul,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm hi)).trans h

def phaseNoise (n : ℕ) : ℝ := 16 / (n:ℝ)^6 + 8 / (n:ℝ)^2

theorem phaseNoise_zero : Tendsto phaseNoise atTop (𝓝 0) := by
  have he (b : ℝ) (m : ℕ) (hm : m ≠ 0) :
      Tendsto (fun n : ℕ => b / (n:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop)
  simpa only [phaseNoise,zero_add] using (he 16 6 (by decide)).add (he 8 2 (by decide))

theorem phase_error (hn : 0 < n) {ψ : ℝ → Hilbert}
    (hp : Precise s c a (wedge n) n ψ) (ht : |t| ≤ a) (hx : ‖ψ t‖ = 1) :
    ‖(amplifier n:ℂ) • phaseMeter n (ψ t) - (phaseSignal s c n t:ℂ) • ψ t‖ ^ 2 ≤
      phaseNoise n := by
  have h := average_cost (B:=rotated n) (f:=rotatedValue s c n t)
    (wedge_nonempty hn) hx (fun _ hi => rotated_norm hi)
    (fun _ _ _ _ hne => rotated_commute hne n)
    (fun i hi => rotated_error hi (hp i hi t ht))
  rw [signal_eq s c t hn,Complex.ofReal_mul,mul_smul,← smul_sub,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have hp' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [amplifier,wedge_card,Nat.cast_pow,phaseNoise]
  field_simp
  ring

#print axioms signal_eq
#print axioms rotated_error
#print axioms phaseNoise_zero
#print axioms phase_error

end ADM.Quantum.Osgood.Pair
