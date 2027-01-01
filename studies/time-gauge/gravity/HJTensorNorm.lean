import HJTensorShift

/-!
# Normalized amplitude tests for the two transverse metric modes

The bilinear pairing is the existing torus integral of the packed
components. Both tensor slots of the off-diagonal polarization count.
Each test annihilates all linearized spatial shifts at the flat
background, so it is well defined on the quotient by those shifts.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

/-- Translation by a quarter wavelength replaces sine by cosine. -/
theorem mode_square_avg {k : ℕ} (hk : 0 < k) : avg (mode k * mode k) = 1/2 := by
  let d : Point := (Real.pi / 2 / (k : ℝ)) • axis 0
  have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have e : mode k * mode k + translate d (mode k * mode k) = 1 := by
    apply eval_ext
    intro x
    have p : (k : ℝ) * (x + d) 0 = (k : ℝ) * x 0 + Real.pi / 2 := by
      simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, if_true,
        mul_one, mul_add, mul_div_cancel₀ _ hn]
    rw [map_add, eval_translate, map_mul, map_mul, mode_eval, mode_eval, p,
      Real.sin_add_pi_div_two, ← pow_two, ← pow_two, Real.sin_sq_add_cos_sq, map_one]
  have a := congrArg avg e
  rw [map_add, avg_translate, avg_one] at a
  linarith

theorem mode_cross_avg {k l : ℕ} (h : k ≠ l) : avg (mode k * mode l) = 0 := by
  have e := mode_energy k (mode l)
  rw [dot_comm, mode_energy, mul_comm (mode l)] at e
  have ne : (l : ℝ)^2 - (k : ℝ)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hsq
    have eq : (l : ℝ) = (k : ℝ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h₁|h₁
      · exact h₁
      · linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
    exact h (Nat.cast_injective (R := ℝ) eq.symm)
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr e))).resolve_left ne

private theorem components (k : ℕ) (a b : ℝ) :
    polarization k a b =
      ![![0,0,0], ![0,a • mode k,b • mode k], ![0,b • mode k,-a • mode k]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact zero_smul ℝ (mode k)

private theorem contraction (k l : ℕ) (a b x y : ℝ) :
    pair (polarization k a b) (polarization l x y) =
      (2 * (a*x + b*y)) • (mode k * mode l) := by
  rw [components, components]
  apply eval_ext
  intro z
  simp [pair, Fin.sum_univ_three, smul_eq_mul]
  ring

private theorem pairing_formula (k l : ℕ) (a b x y : ℝ) :
    pairing (polarizedMode k a b) (polarizedMode l x y) =
      2 * (a*x + b*y) * avg (mode k * mode l) := by
  rw [polarizedMode, polarizedMode, pairing_pack, Symbol.test, Symbol.contract, zero_mul,
    add_zero, contraction, map_smul, smul_eq_mul]
  rfl

theorem polarizedMode_pairing {k : ℕ} (hk : 0 < k) (a b x y : ℝ) :
    pairing (polarizedMode k a b) (polarizedMode k x y) = a*x+b*y := by
  rw [pairing_formula, mode_square_avg hk]
  ring

theorem polarizedMode_orthogonal {k l : ℕ} (h : k ≠ l) (a b x y : ℝ) :
    pairing (polarizedMode k a b) (polarizedMode l x y) = 0 := by
  rw [pairing_formula, mode_cross_avg h, mul_zero]

theorem polarizedMode_positive {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < pairing (polarizedMode k a b) (polarizedMode k a b) := by
  rw [polarizedMode_pairing hk, ← pow_two, ← pow_two]
  rcases h with ha|hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

theorem tensorMode_pairing {k : ℕ} (hk : 0 < k) :
    pairing (tensorMode k) (tensorMode k) = 1 := by
  rw [tensorMode, polarizedMode_pairing hk, one_mul, zero_mul, add_zero]

/-- Self-adjointness of the second variation pairs a nonzero Hessian
eigenvalue against the zero eigenvalue of a spatial shift. -/
theorem polarizedMode_shift (k : ℕ) (a b : ℝ) (X : Vec R) :
    pairing (polarizedMode k a b) ((tangent X).X (flat 0)) = 0 := by
  by_cases hk : 0 < k
  · have e := region.symmetric (flat 0) (U 1) (polarizedMode k a b) ((tangent X).X (flat 0))
    rw [U_hess_polarized, U_hess_shift, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · have hm : mode k = 0 := by
      apply eval_ext
      intro x
      simp [mode_eval, Nat.eq_zero_of_not_pos hk]
    have hv : polarizedMode k a b = 0 := by
      funext j
      rcases j with _|⟨i,l⟩
      · rfl
      · change polarization k a b i l = 0
        rw [polarization, hm, smul_zero]
    rw [hv, map_zero, LinearMap.zero_apply]

/-- A pure trace metric test and an arbitrary scalar test contribute zero. -/
theorem polarizedMode_trace_pairing (k : ℕ) (a b : ℝ) (f s : R) :
    pairing (polarizedMode k a b) (pack (f • delta, s)) = 0 := by
  rw [polarizedMode, pairing_pack, Symbol.test, Symbol.contract, zero_mul, add_zero,
    pair_mul, pair_comm, polarization_trace, mul_zero, map_zero]

#print axioms mode_square_avg
#print axioms mode_cross_avg
#print axioms polarizedMode_pairing
#print axioms polarizedMode_orthogonal
#print axioms polarizedMode_positive
#print axioms tensorMode_pairing
#print axioms polarizedMode_shift
#print axioms polarizedMode_trace_pairing

/-- Only spatial shift directions at the flat origin are removed.
In particular this quotient does not declare trace variations gauge. -/
def linearShifts : Submodule ℝ (Fields J) :=
  Submodule.span ℝ (Set.range (fun X : Vec R => (tangent X).X (flat 0)))

abbrev SpatialTangent := (Fields J) ⧸ linearShifts

/-- A real linear measurement on perturbations modulo spatial shifts. -/
def tensorReadout (k : ℕ) (a b : ℝ) : SpatialTangent →ₗ[ℝ] ℝ :=
  linearShifts.liftQ (pairing (polarizedMode k a b)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    exact polarizedMode_shift k a b X)

theorem tensorReadout_apply (k : ℕ) (a b : ℝ) (w : Fields J) :
    tensorReadout k a b (linearShifts.mkQ w) = pairing (polarizedMode k a b) w := rfl

theorem tensorReadout_trace (k : ℕ) (a b : ℝ) (f s : R) :
    tensorReadout k a b (linearShifts.mkQ (pack (f • delta, s))) = 0 :=
  polarizedMode_trace_pairing k a b f s

theorem polarizedMode_class_ne_zero {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    linearShifts.mkQ (polarizedMode k a b) ≠ 0 := by
  intro e
  have p := polarizedMode_positive hk h
  rw [← tensorReadout_apply, e, map_zero] at p
  exact p.false

/-- A detector with amplitudes (a,b) recovers the corresponding linear
combination of the two coefficients at its own frequency. -/
theorem tensorReadout_sum {k : ℕ} (hk : 0 < k) {s : Finset ℕ} (hs : k ∈ s)
    (a b : ℝ) (x y : ℕ → ℝ) :
    tensorReadout k a b (∑ l ∈ s, linearShifts.mkQ (polarizedMode l (x l) (y l))) =
      a * x k + b * y k := by
  rw [map_sum, Finset.sum_eq_single_of_mem k hs]
  · rw [tensorReadout_apply, polarizedMode_pairing hk]
  · intro l _ h
    rw [tensorReadout_apply, polarizedMode_orthogonal (Ne.symm h)]

theorem tensor_coefficients_unique {s : Finset ℕ} (x y : ℕ → ℝ)
    (h : ∑ l ∈ s, linearShifts.mkQ (polarizedMode l (x l) (y l)) = 0)
    {k : ℕ} (hk : 0 < k) (hs : k ∈ s) : x k = 0 ∧ y k = 0 := by
  have a := tensorReadout_sum hk hs 1 0 x y
  have b := tensorReadout_sum hk hs 0 1 x y
  rw [h, map_zero, one_mul, zero_mul, add_zero] at a
  rw [h, map_zero, zero_mul, one_mul, zero_add] at b
  exact ⟨a.symm, b.symm⟩

#print axioms tensorReadout_apply
#print axioms tensorReadout_trace
#print axioms polarizedMode_class_ne_zero
#print axioms tensorReadout_sum
#print axioms tensor_coefficients_unique
end ADM.Quantum.HJ
