import ModularTime.AreaAmbiguity

/-! Reading a batch of real doublets. The analytic inputs are specified
explicitly. P and Q below sum over the M doublets, not their average.
Q includes the reference shear subtraction. -/
noncomputable section
namespace ModularTime.Gowdy.Radial
open Real Finset Cov
set_option maxHeartbeats 780000

/-- Scalar Hardy step after the divergence identity and Cauchy.
I is the expected reciprocal squared radius. -/
theorem hardy {M I Q : ℝ} (hi : 0 ≤ I) (hq : 0 ≤ Q)
    (h : ((M-1)*I)^2 ≤ I*Q) : (M-1)^2*I ≤ Q := by
  rcases hi.eq_or_lt with he|he
  · rwa [← he,mul_zero]
  apply le_of_mul_le_mul_left _ he
  linarith only [h]

/-- The correction divides total measured power by M-1.
No concentration of empirical second moments is assumed. -/
theorem position {M P I Q r : ℝ} (hm : 1 < M) (hr : 0 < r)
    (hh : (M-1)^2 * I ≤ Q) :
    r*(P/(M-1)) + (M-1)*I/r - 2 ≤
      M/(M-1)*((r*P+Q/r)/M)-2 := by
  have hp : 0 < M := by linarith
  have hx := sub_pos.mpr hm
  field_simp
  linarith only [hh]

/-- At squared radius t the auxiliary precision has Gamma law with
shape k=M-1 and rate t. The b-Fourier transform contributes a shifted
radial derivative. Write F=|f|², H=|2f'-iβf|², D=Re(conj f*(2f'-iβf)). -/
def integrand (k t ρ F H D : ℝ) :=
  ρ * F + (H + (2*k/t-ρ)^2*F + 2*(2*k/t-ρ)*D)/ρ

theorem expand {ρ : ℝ} (hp : 0 < ρ) (k t F H D : ℝ) :
    integrand k t ρ F H D =
      2*ρ*F + ρ⁻¹*(H + (2*k/t)^2*F + 2*(2*k/t)*D) - 2*(2*k/t)*F - 2*D := by
  unfold integrand
  field_simp
  ring

theorem gamma {k t : ℝ} (hk : 1 < k) (ht : 0 < t) (F H D : ℝ) :
    2*(k/t)*F + t/(k-1)*(H + (2*k/t)^2*F + 2*(2*k/t)*D) - 2*(2*k/t)*F - 2*D =
      t/(k-1)*H + 2*(k+1)/(k-1)*(D+k*F/t) := by
  have hp := sub_pos.mpr hk
  field_simp
  ring

/-- The boundary term integrates to zero. Angular derivatives add
a nonnegative amount to the actual kinetic moment. -/
theorem joint {k P Q r D A : ℝ} (hk : 1 < k) (hr : 0 < r)
    (hd : D = 0) (ha : A ≤ Q) :
    r*(P/(k-1)) + (A/(k-1)+2*(k+1)/(k-1)*D)/r - 2 ≤
    (k+1)/(k-1)*((r*P+Q/r)/(k+1))-2 := by
  have hp := sub_pos.mpr hk
  have hq : 0 < k+1 := by linarith
  rw [hd,mul_zero,add_zero]
  field_simp
  linarith only [ha]

theorem sum_cost {I : Type*} [Fintype I] {M d E : ℝ} {w e z : I → ℝ}
    (hd : 0 ≤ d) (hm : d < M) (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i * e i ≤ E)
    (hz : ∀ i, z i ≤ M/(M-d)*(e i+2)-2) :
    ∑ i, w i * z i ≤ E + d/(M-d)*(E+2*∑ i, w i) := by
  have hp := sub_pos.mpr hm
  have h (i : I) : w i * z i ≤ M/(M-d)*(w i*e i) + 2*(d/(M-d))*w i := by
    apply le_trans (mul_le_mul_of_nonneg_left (hz i) (hw i))
    exact le_of_eq (by field_simp; ring)
  apply le_trans (sum_le_sum (fun i _ => h i))
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h0 : 0 < M := hd.trans_lt hm
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ M/(M-d))) le_rfl)
  exact le_of_eq (by field_simp; ring)

end ModularTime.Gowdy.Radial
