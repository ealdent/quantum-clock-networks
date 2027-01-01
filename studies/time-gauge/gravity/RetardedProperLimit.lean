import RetardedProperLine

/-! # Large-volume limits of the actual unpolarized normal words -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

theorem responseLine_zero (u : Interaction) (z : Q) (f k : R) :
    integralLine (responseInteraction u) z (f*k) 0 = frequencySq u * avg (f*k) := by
  rw [integralLine_zero,response_val,frequencySq]

theorem proper_line (u : Interaction) (Λ : ℝ) (z : Q) (t : ℝ) (f k : R) :
    proper u Λ (path z t) f k =
      ((Real.exp (-4/3*t) * (correction z f k + Real.exp (-t)^2 * degreeTwo z f k +
        Real.exp (-t)^4 * degreeFour z f k) +
        integralLine (responseInteraction (Half.effective u Λ)) z (f*k) (Real.exp (-t)) : ℝ) : ℂ) := by
  rw [proper_path,integralLine,response_val]

theorem decay {a : ℝ} (h : a < 0) :
    Tendsto (fun t : ℝ => Real.exp (a*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)

theorem small :
    Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

theorem geometry_limit (z : Q) (f k : R) :
    Tendsto (fun t : ℝ => correction z f k + Real.exp (-t)^2 * degreeTwo z f k +
      Real.exp (-t)^4 * degreeFour z f k) atTop (𝓝 (correction z f k)) := by
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_mul,add_zero] using (((small.pow 2).mul_const (degreeTwo z f k)).const_add
      (correction z f k)).add ((small.pow 4).mul_const (degreeFour z f k))

/-- Every smooth interaction has a universal response at leading order. -/
theorem proper_limit (u : Interaction) (Λ : ℝ) (z : Q) (f k : R) :
    Tendsto (fun t => proper u Λ (path z t) f k) atTop
      (𝓝 ((frequencySq (Half.effective u Λ) * avg (f*k) : ℝ) : ℂ)) := by
  simp only [proper_line]
  have hg := (decay (show (-4:ℝ)/3 < 0 by norm_num)).mul (geometry_limit z f k)
  have hu := (integralLine_derivative (responseInteraction (Half.effective u Λ)) z (f*k) 0
    ).continuousAt.tendsto.comp small
  simpa only [zero_mul,zero_add,responseLine_zero,Function.comp_def] using (hg.add hu).ofReal

theorem responseLine_limit (u : Interaction) (z : Q) (f k : R) :
    Tendsto (fun t : ℝ => Real.exp (4/3*t) *
      (integralLine (responseInteraction u) z (f*k) (Real.exp (-t)) -
        frequencySq u * avg (f*k) -
        Real.exp (-t) * (linearCoefficient u * avg (f*k*phi z)))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨small,Eventually.of_forall fun t => (Real.exp_pos (-t)).ne'⟩
  have h2 := (integralLine_taylor (responseInteraction u) z (f*k)).comp h
  have hd := (decay (show (-2:ℝ)/3 < 0 by norm_num)).mul h2
  rw [zero_mul] at hd
  apply hd.congr
  intro t
  dsimp only [Function.comp_apply]
  have he : Real.exp (-2/3*t) = Real.exp (4/3*t) * Real.exp (-t)^2 := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have e : integralLine (Chern.nextInteraction (responseInteraction u)) z (f*k*phi z) 0 =
      linearCoefficient u * avg (f*k*phi z) := integralLine_zero _ _ _
  rw [responseLine_zero,e,he]
  field_simp [Real.exp_ne_zero]

/-- After the constant and odd first-order terms are removed, the
first surviving coefficient is the metric energy with curvature. -/
theorem correction_limit (u : Interaction) (Λ : ℝ) (z : Q) (f k : R) :
    Tendsto (fun t => Real.exp (4/3*t) * ((proper u Λ (path z t) f k).re -
      frequencySq (Half.effective u Λ) * avg (f*k) -
      Real.exp (-t) * (linearCoefficient (Half.effective u Λ) * avg (f*k*phi z))))
      atTop (𝓝 (correction z f k)) := by
  have hh := (geometry_limit z f k).add (responseLine_limit (Half.effective u Λ) z f k)
  rw [add_zero] at hh
  apply hh.congr
  intro t
  rw [proper_line,Complex.ofReal_re]
  have he : Real.exp (4/3*t) * Real.exp (-4/3*t) = 1 := by
    rw [← Real.exp_add,show (4:ℝ)/3*t + -4/3*t = 0 by ring,Real.exp_zero]
  conv_rhs => rw [mul_sub,mul_sub,mul_add,← mul_assoc,he,one_mul]
  ring

theorem correction_limit_of_even (u : Interaction) (Λ : ℝ) (z : Q) (f k : R)
    (h : linearCoefficient (Half.effective u Λ) = 0) :
    Tendsto (fun t => Real.exp (4/3*t) * ((proper u Λ (path z t) f k).re -
      frequencySq (Half.effective u Λ) * avg (f*k)))
      atTop (𝓝 (correction z f k)) := by
  simpa only [h,zero_mul,mul_zero,sub_zero] using correction_limit u Λ z f k

#print axioms proper_limit
#print axioms responseLine_limit
#print axioms correction_limit
#print axioms correction_limit_of_even
end ADM.Quantum.Retarded
