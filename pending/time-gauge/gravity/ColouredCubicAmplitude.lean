import ColouredCubicCompare

/-! # The massive three-particle amplitude

A one-body covariance contributes its square root per leg.
The powers b and s act on the amplitude, before taking its norm. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def covariance (m a : ℝ) (k : Label) : ℝ := (2*omega m k)^(-a)
def source (m a : ℝ) (p : Pair) : ℝ :=
  Real.sqrt (covariance m a p.1 * covariance m a p.2 * covariance m a (last p))

def amplitude (m a b s : ℝ) (p : Pair) : ℝ :=
  source m a p * (energy m p ^ (-b) * logEnergy m p ^ (-s))

theorem covariance_free (m : ℝ) (k : Label) :
    covariance m 1 k = (2*omega m k)⁻¹ := by
  rw [covariance,Real.rpow_neg_one]

theorem free_amplitude {m : ℝ} (hm : 0 < m) (p : Pair) :
    energy m p * amplitude m 1 1 0 p = source m 1 p := by
  rw [amplitude,Real.rpow_neg_one,neg_zero,Real.rpow_zero,mul_one,mul_left_comm,
    mul_inv_cancel₀ (energy_pos hm p).ne',mul_one]

theorem covariance_pos {m : ℝ} (hm : 0 < m) (a : ℝ) (k : Label) :
    0 < covariance m a k := Real.rpow_pos_of_pos (mul_pos (by norm_num) (omega_pos hm k)) _

theorem amplitude_pos {m : ℝ} (hm : 0 < m) (a b s : ℝ) (p : Pair) :
    0 < amplitude m a b s p := by
  have h := covariance_pos hm a
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (h _) (h _)) (h _)))
    (mul_pos (Real.rpow_pos_of_pos (energy_pos hm _) _) (Real.rpow_pos_of_pos ((log_compare hm).pos _) _))

private theorem convert_power {ι : Type} {f : ι → ℝ} {k : ι → ℕ}
    (h : Comparable f (fun i => 2^k i)) (a : ℝ) :
    Comparable (fun i => f i ^ a) (fun i => ((2:ℝ)^a)^k i) := by
  have e (i : ι) : ((2:ℝ)^k i)^a = ((2:ℝ)^a)^k i := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  simpa only [e] using h.rpow a

theorem covariance_compare {m : ℝ} (hm : 0 < m) (a : ℝ) :
    Comparable (covariance m a) (fun k => ((2:ℝ)^(-a))^level k) := by
  apply convert_power (f:=fun k => 2*omega m k) (k:=level)
  refine ⟨fun _ => by positivity,2*min m 1,2*(m+4),by positivity,by positivity,fun k => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (omega_lo hm _) (by norm_num),
    mul_le_mul_of_nonneg_left (omega_hi hm _) (by norm_num)⟩

theorem source_sq {m : ℝ} (hm : 0 < m) (a : ℝ) (p : Pair) :
    source m a p ^ 2 = covariance m a p.1 * covariance m a p.2 * covariance m a (last p) :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (covariance_pos hm a _).le
    (covariance_pos hm a _).le) (covariance_pos hm a _).le)

private theorem square_power {x : ℝ} (hx : 0 < x) (b : ℝ) :
    (x^(-b))^2 = x^(-(2*b)) := by
  rw [←Real.rpow_mul_natCast hx.le]
  congr 1
  push_cast
  ring

theorem square_compare {m : ℝ} (hm : 0 < m) (a b s : ℝ) :
    Comparable (fun p => amplitude m a b s p ^ 2) (model a b s) := by
  have h := covariance_compare hm a
  have h₀ := ((h.comp (fun p : Pair => p.1)).mul (h.comp Prod.snd)).mul (h.comp last)
  have h₁ := (convert_power (k:=shell) (energy_compare hm) (-(2*b))).mul
    ((log_compare hm).rpow (-(2*s)))
  have e (p : Pair) : amplitude m a b s p ^ 2 =
      covariance m a p.1 * covariance m a p.2 * covariance m a (last p) *
      (energy m p ^ (-(2*b)) * logEnergy m p ^ (-(2*s))) := by
    rw [amplitude,mul_pow,mul_pow,source_sq hm,square_power (energy_pos hm p),
      square_power ((log_compare hm).pos _)]
  simp only [e]
  exact h₀.mul h₁

theorem amplitude_test {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    Summable (fun p => amplitude m a b s p ^ 2) ↔ critical a b s :=
  (square_compare hm a b s).summable_iff.trans (model_test ha hb s)

/-- For the free variance and one energy denominator, each dyadic block
already contributes at least a fixed positive multiple of its frequency. -/
theorem free_block {m : ℝ} (hm : 0 < m) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d * 2^n ≤ ∑ p ∈ patch n, amplitude m 1 1 0 p ^ 2 := by
  obtain ⟨_,d,_,hd,_,e⟩ := square_compare hm 1 1 0
  refine ⟨d,hd,fun n => ?_⟩
  have h := patch_lower (r:=((2:ℝ)^(-(1:ℝ)))) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    (w:=tailWeight ((2:ℝ)^(-(2*(1:ℝ)))) (2*0)) (fun j => by unfold tailWeight; positivity) n
  rw [tailWeight,←mul_assoc,←mul_pow] at h
  have t : (64 * ((2:ℝ)^(-(1:ℝ)))^3 * (2:ℝ)^(-(2*(1:ℝ))))^n *
      ((n:ℝ)+1)^(-(2*(0:ℝ))) = 2^n := by norm_num
  rw [t] at h
  exact (mul_le_mul_of_nonneg_left h hd.le).trans (by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => (e p).1))

#print axioms free_amplitude
#print axioms square_compare
#print axioms amplitude_test
#print axioms free_block
end ADM.Quantum.HalfFock.ColouredCubic
