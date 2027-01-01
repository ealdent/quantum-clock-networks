import GowdySpectrumClock

/-!
# Finite-window estimators, without a known duration

A linear combination of three finite sums cancels the quadratic
polynomial in the cutoff exactly. The remaining harmonic divergence
selects the inverse-area coefficient despite summable measurement
errors in the extracted line.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Calibration

def partialSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i

def triple (g : ℕ → ℝ) (n : ℕ) := 3*g n - 3*g (2*n) + g (3*n)

def subleading (f : ℕ → ℝ) (n : ℕ) :=
  16 * triple (partialSum f) n / triple harmonicSum n

theorem harmonic_step (n : ℕ) : harmonicSum (2*n) ≤ harmonicSum n + 1 := by
  rw [two_mul,harmonicSum,harmonicSum,Finset.sum_range_add]
  apply add_le_add_left
  have he : ∑ i ∈ Finset.range n, 1/freq (n+i) ≤ ∑ _i ∈ Finset.range n, 1/freq n := by
    refine Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (freq_pos _) ?_
    simp only [freq,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  apply he.trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_div_assoc,mul_one,
    div_le_iff₀ (freq_pos n),one_mul]
  exact le_add_of_nonneg_right zero_le_one

theorem triple_diverges : Tendsto (triple harmonicSum) atTop atTop := by
  have hl (n : ℕ) : harmonicSum n - 2 ≤ triple harmonicSum n := by
    have hm : harmonicSum (2*n) ≤ harmonicSum (3*n) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => one_div_nonneg.mpr (freq_pos i).le)
    unfold triple
    linarith [harmonic_step n]
  rw [tendsto_atTop]
  intro B
  filter_upwards [harmonic_diverges.eventually (eventually_ge_atTop (B+2))] with n hn
  linarith [hl n]

theorem partial_model (a t : ℝ) (n : ℕ) :
    partialSum (model a t) n =
      (t-a)*n*((n:ℝ)+1)/4 + ((1/a-1/t)/16)*harmonicSum n := by
  induction n with
  | zero => simp [partialSum,harmonicSum]
  | succ n ih =>
    unfold partialSum harmonicSum at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,model,Nat.cast_succ]
    simp only [freq]
    ring

theorem triple_model (a t : ℝ) (n : ℕ) :
    triple (partialSum (model a t)) n = ((1/a-1/t)/16)*triple harmonicSum n := by
  simp only [triple,partial_model,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem triple_limit {g : ℕ → ℝ} {c : ℝ} (h : Tendsto g atTop (𝓝 c)) :
    Tendsto (triple g) atTop (𝓝 c) := by
  have h₂ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (by intro n; dsimp; omega) tendsto_id
  have h₃ : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (by intro n; dsimp; omega) tendsto_id
  have he := ((h.const_mul 3).sub ((h.comp h₂).const_mul 3)).add (h.comp h₃)
  rwa [sub_self,zero_add] at he

variable {a t : ℝ} {f : ℕ → ℝ}

theorem Fits.subleading_limit (h : Fits f a t) :
    Tendsto (subleading f) atTop (𝓝 (1/a-1/t)) := by
  let e := fun i => f i - model a t i
  have hs : Tendsto (partialSum e) atTop (𝓝 (∑' i, e i)) :=
    (show Summable e from h).hasSum.tendsto_sum_nat
  have he (n : ℕ) : triple (partialSum e) n =
      triple (partialSum f) n - (1/a-1/t)/16 * triple harmonicSum n := by
    rw [←triple_model]
    simp only [partialSum,triple,e,Finset.sum_sub_distrib]
    ring
  have hn := (((triple_limit hs).const_mul 16).div_atTop triple_diverges).const_add (1/a-1/t)
  rw [add_zero] at hn
  refine hn.congr' ?_
  filter_upwards [triple_diverges.eventually (eventually_gt_atTop 0)] with n hpos
  simp only [he,subleading]
  field_simp
  ring

def estimate (f : ℕ → ℝ) (n : ℕ) : ℝ × ℝ :=
  let d := leading f n
  let q := subleading f n
  let total := Real.sqrt (d^2 + 4*d/q)
  ((total-d)/2,(total+d)/2)

theorem endpoint_sum (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    Real.sqrt ((t-a)^2+4*(t-a)/(1/a-1/t)) = t+a := by
  have hi : 1/a-1/t = (t-a)/(a*t) := by field_simp
  rw [hi,div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  rw [show (t-a)^2+4*(a*t) = (t+a)^2 by ring,Real.sqrt_sq (by positivity)]

theorem Fits.estimate_limit (h : Fits f a t) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    Tendsto (estimate f) atTop (𝓝 (a,t)) := by
  have hq : 1/a-1/t ≠ 0 := by
    rw [one_div,one_div,sub_ne_zero,Ne,inv_inj]
    exact Ne.symm hne
  have hs := ((h.elapsed.pow 2).add ((h.elapsed.const_mul 4).div h.subleading_limit hq)).sqrt
  rw [endpoint_sum ha ht hne] at hs
  have he := ((hs.sub h.elapsed).div_const 2).prodMk_nhds ((hs.add h.elapsed).div_const 2)
  rw [show (t+a-(t-a))/2 = a by ring,show (t+a+(t-a))/2 = t by ring] at he
  exact he

theorem finite_data (f g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (h : ∀ i < 3*n, f i = g i) :
    estimate f n = estimate g n := by
  have hp (m : ℕ) (hm : m ≤ 3*n) : partialSum f m = partialSum g m :=
    Finset.sum_congr rfl fun i hi => h i ((Finset.mem_range.mp hi).trans_le hm)
  simp only [estimate,leading,subleading,triple,h n (by omega),hp n (by omega),
    hp (2*n) (by omega),hp (3*n) le_rfl]

#print axioms triple_diverges
#print axioms Fits.subleading_limit
#print axioms Fits.estimate_limit
#print axioms finite_data
end Calibration
end ADM.Gowdy.Operator.Spectrum
