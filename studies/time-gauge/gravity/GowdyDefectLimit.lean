import GowdyDefectHigh

/-! # Convergence of the integrated nonlinear constraints -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) {z : Point} {k t : ℝ}

/-- The possible departure from a pure null branch is exactly a sum of squares. -/
theorem Pair.level_gap (f : Pair k) (ht : 0 < t) :
    f.level t + t * f.slope = ((f.c.p t + k*t*f.s.q t)^2 +
      (f.s.p t - k*t*f.c.q t)^2) / 4 := by
  rw [level,slope,Mode.angular,← f.c.wronskian f.s ht]
  ring

theorem level_eq (x : Sample) (ht : 0 < x.2.1) :
    (high A x.1).level x.2.1 =
      (e₁ A x ^ 2 + e₂ A x ^ 2)/4 + x.2.1 * J A := by
  have h := (high A x.1).level_gap ht
  rw [slope_high] at h
  unfold e₁ e₂ κ
  linarith

theorem level_limit (hz : 0 < z.1) :
    Tendsto (fun x : Sample => (high A x.1).level x.2.1) (near z) (𝓝 (z.1*J A)) := by
  have h := ((((first_zero A hz).pow 2).add ((second_zero A hz).pow 2)).div_const 4).add
    ((at_time z).mul_const (J A))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,zero_div] at h
  exact h.congr' ((positive hz).mono fun x hx => (level_eq A x hx).symm)

theorem level_residual (hz : 0 < z.1) :
    Tendsto (fun x : Sample => (high A x.1).G x.2) (near z)
      (𝓝 (J A * (z.1 - z.2))) := by
  have hp := (high_bounds A hz).2.1.times_zero (q_zero A hz)
  have h := ((level_limit A hz).add (hp.div_const 2)).add
    ((at_space z).const_mul (-J A))
  rw [show z.1 * J A + 0 / 2 + -J A * z.2 = J A * (z.1-z.2) by ring] at h
  refine h.congr fun x => ?_
  rw [Pair.gamma_eq, slope_high]

theorem cross_scaled (x : Sample) :
    (low A).cross (high A x.1) x.2 =
      ((low A).p x.2 * (high A x.1).q x.2 +
        ((low A).v x.2 * (high A x.1).u x.2 - (high A x.1).p x.2 * (low A).q x.2) *
          (1/κ x)^2 - ((high A x.1).v x.2 / κ x) * ((low A).u x.2 / κ x))
        / (1 - (1/κ x)^2) := by
  have hk := K_pos x.1
  unfold Pair.cross κ
  rw [div_eq_div_iff]
  · field_simp
    ring
  · exact sub_ne_zero.mpr (K_gap _)
  · have he : 1/K x.1 < 1 := (div_lt_one hk).mpr (K_gt _)
    exact sub_ne_zero.mpr (pow_lt_one₀ (by positivity) he (by decide : 2 ≠ 0)).ne'

theorem cross_zero (hz : 0 < z.1) :
    Tendsto (fun x : Sample => (low A).cross (high A x.1) x.2) (near z) (𝓝 0) := by
  obtain ⟨hq,hp,hu,hv⟩ := (low A).smooth z hz
  obtain ⟨_,hf,hg,hh⟩ := high_bounds A hz
  have bq := Bdd.of_limit (hq.continuousAt.tendsto.comp (at_point z))
  have bp := Bdd.of_limit (hp.continuousAt.tendsto.comp (at_point z))
  have bu := Bdd.of_limit (hu.continuousAt.tendsto.comp (at_point z))
  have bv := Bdd.of_limit (hv.continuousAt.tendsto.comp (at_point z))
  have hi : Tendsto (fun x => (1 / κ x)^2) (near z) (𝓝 0) := by
    simpa using (inv_limit z).pow 2
  have h := (((bp.times_zero (q_zero A hz)).add
    (((bv.mul hg).add (hf.mul bq).neg).times_zero hi)).sub
      (hh.times_zero bu.div_k)).div (hi.const_sub 1) (by norm_num)
  simp only [add_zero,sub_zero,zero_div] at h
  refine h.congr fun x => ?_
  rw [cross_scaled]
  simp only [Pi.div_apply,Function.comp_apply,sub_eq_add_neg]

theorem phi_limit (hz : 0 < z.1) :
    Tendsto (fun x : Sample => phi A x.1 x.2) (near z) (𝓝 ((low A).q z)) := by
  simpa only [add_zero] using
    (((low A).smooth z hz).1.continuousAt.tendsto.comp (at_point z)).add (q_zero A hz)

theorem gamma_limit (hz : 0 < z.1) :
    Tendsto (fun x : Sample => gamma A x.1 x.2) (near z) (𝓝 (effective A z)) := by
  simpa only [add_zero] using ((((low A).smooth_G.at_point z hz).continuousAt.tendsto.comp
    (at_point z)).add (level_residual A hz)).add (cross_zero A hz)

#print axioms Pair.level_gap
#print axioms level_limit
#print axioms phi_limit
#print axioms gamma_limit

end ADM.Gowdy.Defect
