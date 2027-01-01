import SliceWeylBandFree
import SliceWeylRecoil

/-! # Differentiating the reference-dependent response without a frequency cutoff. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

def paidRate (n : ℤ) := rate n + (|(n:ℝ)| + 2)

def costPulse (p : Profile δ) (x t : ℝ) :=
  pulse p (fun n => paidRate n*t) x

def initial (p : Profile δ) (x : ℝ) :=
  ∑' n : ℤ, (|(n:ℝ)|+2) / Real.sqrt ((n:ℝ)^2+2) * p.a n * Real.cos (n*x)

theorem paid_neg (n : ℤ) : paidRate (-n) = paidRate n := by
  simp [paidRate,rate_neg]

theorem paid_pos (n : ℤ) : 0 < paidRate n :=
  add_pos (rate_pos n) (by positivity)

theorem paid_le (n : ℤ) : paidRate n / rate n ≤ 4 := by
  apply (div_le_iff₀ (rate_pos n)).2
  unfold paidRate
  have h : |(n:ℝ)| ≤ rate n :=
    (sq_le_sq₀ (abs_nonneg _) (rate_pos n).le).mp (by rw [sq_abs,rate_sq]; linarith)
  linarith [rate_ge n]

theorem cost_zero (p : Profile δ) (x : ℝ) : costPulse p x 0 = 0 := by
  simp [costPulse,pulse]

theorem cost_diff (p : Profile δ) (x : ℝ) : HasDerivAt (costPulse p x)
    (∑' n : ℤ, p.a n * Real.cos (n*x) * (paidRate n / rate n)) 0 := by
  let g (n : ℤ) (y : ℝ) := p.a n * Real.cos (n*x) * (Real.sin (paidRate n*y) / rate n)
  let d (n : ℤ) (y : ℝ) := p.a n * Real.cos (n*x) *
    (Real.cos (paidRate n*y) * paidRate n / rate n)
  have h (n : ℤ) (y : ℝ) : HasDerivAt (g n) (d n y) y := by
    simpa only [d,g,mul_one] using
      ((((hasDerivAt_id' y).const_mul (paidRate n)).sin.div_const (rate n)).const_mul
        (p.a n * Real.cos (n*x)))
  have hb (n : ℤ) (y : ℝ) : ‖d n y‖ ≤ p.a n * 4 := by
    dsimp only [d]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (p.nonneg _),
      mul_div_assoc,abs_mul,abs_of_pos (div_pos (paid_pos _) (rate_pos _))]
    exact mul_le_mul (mul_le_of_le_one_right (p.nonneg _) (Real.abs_cos_le_one _))
      ((mul_le_of_le_one_left (div_pos (paid_pos n) (rate_pos n)).le
        (Real.abs_cos_le_one _)).trans (paid_le n))
        (by have := paid_pos n; have := rate_pos n; positivity) (p.nonneg n)
  have h0 : Summable (fun n => g n 0) := by simp [g]; exact summable_zero
  simpa only [g,d,mul_zero,Real.cos_zero,one_mul] using
    hasDerivAt_tsum (y₀:=0) (p.summable.mul_right 4) h hb h0 (0:ℝ)
theorem exterior_diff (p : Profile δ) (hx : δ < |Real.sin (x/2)|) :
    HasDerivAt (costPulse p x) (initial p x) 0 := by
  have hc := cos_sum p x
  rw [p.probe_support hx] at hc
  have hh := hc.add (full_sum p hx)
  rw [zero_add,← (full_sum p hx).tsum_eq] at hh
  have hs : HasSum (fun n : ℤ => p.a n * Real.cos (n*x) * (paidRate n / rate n))
      (initial p x) := by
    refine hh.congr_fun fun n => ?_
    rw [paidRate,add_div,div_self (rate_pos n).ne',rate,lineFreq,
      add_comm 2 ((n:ℝ)^2)]
    ring
  rw [← hs.tsum_eq]
  exact cost_diff p x

theorem exterior_response (p : Profile δ) (hx : δ < |Real.sin (x/2)|)
    (hb : height < initial p x) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, height < costPulse p x t / t := by
  have h := (exterior_diff p hx).tendsto_slope_zero
  simpa only [zero_add,cost_zero,sub_zero,smul_eq_mul,div_eq_inv_mul] using
    h.eventually (lt_mem_nhds hb)

#print axioms paid_neg
#print axioms paid_pos
#print axioms paid_le
#print axioms cost_zero
#print axioms cost_diff
#print axioms exterior_diff
#print axioms exterior_response

end Tidal.Recoil

end ADM.Slice
