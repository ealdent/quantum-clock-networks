import ModularTime.AreaClockExtend

/-! Summing the trace estimate and normalizing its converse. The
extra orthogonal flag has zero occupation. It uses at most half of
the derivative budget for the unnormalized packet. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Set MeasureTheory Finset
set_option maxHeartbeats 1000000

variable {I : Type*} [Fintype I] {w : I → ℝ} {t : ℝ}

theorem whole_trace (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (x y : I → ℝ → ℝ) (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (hd : ∀ i z, HasDerivAt (x i) (y i z) z)
    (h1 : ∑ i, (∫ z in (0:ℝ)..1, a i*(x i z)^2) ≤ 1)
    (h2 : ∑ i, (∫ z in (0:ℝ)..1, b i*(y i z)^2) ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) : ∑ i, weight (a i) (b i)*(x i t)^2 ≤ 3 := by
  have hh := sum_le_sum (s:=univ) (fun i _ => trace (ha i) (hb i) (hx i) (hy i) (hd i) ht)
  rw [sum_add_distrib,← mul_sum] at hh
  linarith only [h1,h2,hh]

theorem whole_extension (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (x : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : ∑ i, weight (a i) (b i)*(x i)^2 ≤ 1) :
    let B := fun i => ∫ z in (0:ℝ)..1, packet (rate (a i) (b i)) t z ^ 2
    (∑ i, a i*B i*(x i)^2) ≤ 1 ∧
    (∑ i, b i*rate (a i) (b i)^2*B i*(x i)^2) ≤ 1 := by
  intro B
  exact ⟨(sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (extend (ha i) (hb i) ht).1 (sq_nonneg _))).trans hs,
    (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (extend (ha i) (hb i) ht).2 (sq_nonneg _))).trans hs⟩

def filler (x : I → ℝ) := √(1 - (∑ i, x i ^ 2) / 2)

theorem normalize (x : I → ℝ) (h : ∑ i, x i ^ 2 ≤ 1) :
    (∑ i, (x i / √2)^2) + filler x ^ 2 = 1 := by
  simp only [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← sum_div]
  rw [filler,Real.sq_sqrt (by linarith : 0 ≤ 1-(∑ i, x i^2)/2)]
  ring

theorem filler_deriv (x y : I → ℝ → ℝ) (h : ∑ i, x i t ^ 2 ≤ 1)
    (hd : ∀ i, HasDerivAt (x i) (y i t) t) :
    HasDerivAt (fun z => filler (fun i => x i z))
      (-(∑ i, x i t*y i t)/(2*filler (fun i => x i t))) t := by
  have hh := HasDerivAt.sum (u:=univ) (fun i _ => (hd i).pow 2)
  have h0 : (∑ i, x i ^ 2) = (fun z => ∑ i, x i z ^ 2) := by
    ext z
    simp only [Finset.sum_apply,Pi.pow_apply]
  simp only [h0,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,← mul_sum] at hh
  have he : 1 - (∑ i, x i t ^ 2)/2 ≠ 0 := by linarith
  have hu := ((hh.div_const 2).const_sub 1).sqrt he
  simpa only [filler,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hu

theorem filler_bound (x y : I → ℝ) (h : ∑ i, x i ^ 2 ≤ 1) (hw : ∀ i, 1 ≤ w i) :
    (∑ i, w i*(y i/√2)^2) + (-(∑ i, x i*y i)/(2*filler x))^2 ≤ ∑ i, w i*(y i)^2 := by
  have h0 := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (y i))
  have h1 := (sum_mul_sq_le_sq_mul_sq univ x y).trans (mul_le_of_le_one_left h0 h)
  have h2 : (∑ i, y i^2) ≤ ∑ i, w i*(y i)^2 :=
    sum_le_sum (fun i _ => le_mul_of_one_le_left (sq_nonneg _) (hw i))
  have h3 : 2 ≤ (2*filler x)^2 := by
    rw [mul_pow,filler,Real.sq_sqrt (by linarith : 0 ≤ 1 - (∑ i, x i^2)/2)]
    linarith
  simp only [div_pow,neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← mul_div_assoc,← sum_div]
  have hu := div_le_div_of_nonneg_left (sq_nonneg (∑ i, x i*y i))
    (by norm_num : (0:ℝ) < 2) h3
  linarith

end ModularTime.Gowdy.ClockTrace
