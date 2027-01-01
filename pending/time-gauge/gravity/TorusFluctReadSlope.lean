import TorusFluctReadUniformNoise

/-! # Uniform recovery of the clock rate -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

theorem decode_deriv {z : ℝ}
    (hh : HasDerivAt (signal R h) z t) (hv : 0 < 1-3*signal R h t/a) :
    HasDerivAt (fun u => decode a (readPair R h u))
      (z/(a*(1 - 3 * signal R h t / a))) t := by
  have hg := ((((hh.const_mul 3).div_const a).const_sub 1).log hv.ne').neg.div_const 3
  apply hg.congr_deriv
  change - (-(3*z/a) / (1 - 3 * signal R h t / a)) / 3 = _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Approx.decode_deriv_uniform (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∃ u : ℝ,
      HasDerivAt (fun v => decode a (readPair R h v)) u t ∧ |u - 1| < ε := by
  let η := ε * minRate a T / 4
  have hη : 0 < η := div_pos (mul_pos hε (minRate_pos ha T)) (by norm_num)
  filter_upwards [H.decoder ha 1 zero_lt_one,H.signal_uniform η hη,
    H.signal_deriv_uniform η hη] with h h₀ hs hd t ht
  obtain ⟨z,hz,hz'⟩ := hd t ht
  have harg : Real.exp (-(3*T))/2 ≤ 1-3*signal R h t/a :=
    (h₀ t ht _ ((dist_self _).trans_le (tolerance_pos ha T zero_lt_one).le)).2.1
  have hv := (half_pos (Real.exp_pos _)).trans_le harg
  have e : a * (1 - 3 * signal R h t / a) = lambda a t - 3*(signal R h t - elapsed a t) := by
    unfold lambda elapsed
    field_simp
    ring
  refine ⟨_,decode_deriv hz hv,?_⟩
  rw [div_sub_one (mul_ne_zero ha hv.ne'),abs_div,div_lt_iff₀ (abs_pos.mpr (mul_ne_zero ha hv.ne'))]
  have hm : minRate a T ≤ |a * (1 - 3 * signal R h t / a)| := by
    rw [abs_mul,abs_of_pos hv,minRate,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left harg (abs_nonneg _)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hm hε.le)
  rw [e,abs_lt]
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz'
  obtain ⟨hs₁,hs₂⟩ := abs_lt.mp (hs t ht)
  unfold η at hz₁ hz₂ hs₁ hs₂
  constructor <;> linarith only [hz₁,hz₂,hs₁,hs₂]

#print axioms decode_deriv
#print axioms Approx.decode_deriv_uniform

end ADM.Quantum.Osgood.Fluct
