import HJUVSample

/-! # Fixed cubic data on the continuum of positive arguments

Two subsequences of the rotation have constant but generally distinct
values. A finite normalized ultraviolet limit makes the two coincide.
The sign condition on the rescaled mode then fixes the remaining sign.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

variable {d a : ℂ}

private theorem cos_ne (n : ℕ) : (Real.cos (n*π):ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  intro h
  have e := Real.sin_sq_add_cos_sq (n*π)
  rw [Real.sin_nat_mul_pi, h] at e
  norm_num at e

private theorem turn_integer (hd : d.im ≠ 0) (n : ℕ) :
    turn d (n*π) = -1/d := by
  have h : d ≠ 0 := fun e => hd (by rw [e, Complex.zero_im])
  have hc := cos_ne n
  simp only [turn, A, B, Real.sin_nat_mul_pi, Complex.ofReal_zero,
    mul_zero, add_zero, sub_zero]
  field_simp

private theorem turn_half (d : ℂ) (n : ℕ) : turn d (n*π+π/2) = d := by
  have hc := cos_ne n
  simp only [turn, A, B, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.sin_nat_mul_pi, Complex.ofReal_zero, neg_zero, mul_zero, zero_add, zero_sub]
  field_simp

private theorem int_top : Tendsto (fun n : ℕ => n*π) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos

private theorem half_top : Tendsto (fun n : ℕ => n*π+π/2) atTop atTop :=
  int_top.atTop_add tendsto_const_nhds

theorem integer_limit (hd : d.im ≠ 0) :
    Tendsto (fun n : ℕ => scaled d (n*π)) atTop (𝓝 (-1/d)) := by
  apply from_turn (d := fun _ => d) int_top
    (Eventually.of_forall fun _ => nonreal_ne _ _ hd)
    (Eventually.of_forall fun _ => B_nonreal _ _ hd)
  simp only [turn_integer hd]
  exact tendsto_const_nhds

theorem half_limit (hd : d.im ≠ 0) :
    Tendsto (fun n : ℕ => scaled d (n*π+π/2)) atTop (𝓝 d) := by
  apply from_turn (d := fun _ => d) half_top
    (Eventually.of_forall fun _ => nonreal_ne _ _ hd)
    (Eventually.of_forall fun _ => B_nonreal _ _ hd)
  simp only [turn_half]
  exact tendsto_const_nhds

theorem fixed_iff (hd : d.im ≠ 0) :
    Tendsto (scaled d) atTop (𝓝 a) ↔ a = d ∧ (d = Complex.I ∨ d = -Complex.I) := by
  constructor
  · intro h
    have e : a = d := tendsto_nhds_unique (h.comp half_top) (half_limit hd)
    have e' : a = -1/d := tendsto_nhds_unique (h.comp int_top) (integer_limit hd)
    have h0 : d ≠ 0 := fun h0 => hd (by rw [h0, Complex.zero_im])
    exact ⟨e, roots.mp (by rw [sq]; exact (eq_div_iff h0).mp (e.symm.trans e'))⟩
  · rintro ⟨rfl,h⟩
    exact (sampled_iff (d := fun _ => a) (roots.mpr h) tendsto_id).mpr tendsto_const_nhds

theorem finite_iff (hd : d.im ≠ 0) :
    (∃ a : ℂ, Tendsto (fun z : ℝ => y d z / z) atTop (𝓝 a)) ↔
      d = Complex.I ∨ d = -Complex.I := by
  constructor
  · rintro ⟨a,ha⟩
    exact ((fixed_iff hd).mp ha).2
  · intro h
    exact ⟨d,(fixed_iff hd).mpr ⟨rfl,h⟩⟩

theorem sign_iff (hd : d.im ≠ 0) (c : ℝ) :
    (Tendsto (scaled d) atTop (𝓝 a) ∧
      ∀ z : ℝ, 0 < z → 0 < ((c:ℂ) / 4 * y d z).im) ↔
    a = d ∧ ((d = Complex.I ∧ 0 < c) ∨ (d = -Complex.I ∧ c < 0)) := by
  rw [fixed_iff hd]
  have pos : (∀ z : ℝ, 0 < z → 0 < ((c:ℂ) / 4 * y d z).im) ↔ 0 < c * d.im :=
    ⟨fun h => (phase_imag_positive c zero_lt_one hd).mp (h 1 zero_lt_one),
      fun h _ hz => (phase_imag_positive c hz hd).mpr h⟩
  rw [pos]
  constructor
  · rintro ⟨⟨e,rfl | rfl⟩,h⟩
    · exact ⟨e,Or.inl ⟨rfl,by simpa using h⟩⟩
    · exact ⟨e,Or.inr ⟨rfl,by simpa using h⟩⟩
  · rintro ⟨e,⟨rfl,h⟩ | ⟨rfl,h⟩⟩
    · exact ⟨⟨e,Or.inl rfl⟩,by simpa using h⟩
    · exact ⟨⟨e,Or.inr rfl⟩,by simpa using h⟩

/-- Selection for any differentiable solution with a finite cubic
limit on the positive axis. The formula is deduced by uniqueness. -/
theorem solution_iff {Y : ℝ → ℂ} (h : ∀ z : ℝ, 0 < z → SolvesAt Y z)
    (hd : Tendsto (cubic Y) (𝓝[>] (0:ℝ)) (𝓝 d)) (c : ℝ) :
    (Tendsto (fun z : ℝ => Y z / z) atTop (𝓝 a) ∧
      ∀ z : ℝ, 0 < z → 0 < ((c:ℂ) / 4 * Y z).im) ↔
    a = d ∧ ((d = Complex.I ∧ 0 < c) ∨ (d = -Complex.I ∧ c < 0)) := by
  have hn := (positive_iff d).mp ⟨Y,h,hd⟩
  have eq (z : ℝ) (hz : 0 < z) := (unique_positive h hd z hz).2
  have he : (fun z : ℝ => Y z / z) =ᶠ[atTop] scaled d := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    rw [eq z hz, scaled]
  rw [tendsto_congr' he, ← sign_iff hn c]
  apply and_congr_right
  intro _
  exact forall_congr' fun z => forall_congr' fun hz => by rw [eq z hz]

/-- The discrete condition permits changes at *every* frequency.
These data are nonreal, have positive imaginary part, and differ from
i at each index, but the normalized limit is still i. -/
theorem varying_data {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) :
    ∃ p : ℕ → ℂ, (∀ n, 0 < (p n).im ∧ p n ≠ Complex.I) ∧
      Tendsto (fun n => scaled (p n) (z n)) atTop (𝓝 Complex.I) := by
  let p (n : ℕ) := Complex.I + (((n:ℝ)+1)⁻¹:ℝ)
  refine ⟨p,?_,(sampled_iff Complex.I_sq hz).mpr ?_⟩
  · intro n
    have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp [p, hn]
  · have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [p, Function.comp_apply, Complex.ofReal_zero, add_zero] using
      (tendsto_inv_atTop_zero.comp t).ofReal.const_add Complex.I

#print axioms varying_data
#print axioms integer_limit
#print axioms half_limit
#print axioms fixed_iff
#print axioms finite_iff
#print axioms sign_iff
#print axioms solution_iff
end ADM.Quantum.HJ.Riccati
