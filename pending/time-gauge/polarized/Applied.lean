import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Weierstrass

/- **Functions of a sharp operator are sharp.** Let `C` be a symmetric operator of norm at most one that acts nearly like the number `x` on a state. Then every continuous function `f` of the operator acts nearly like `f x`, evenly for all such operators, numbers and states. If the values of `f` have the size one, the function of the operator does not change the length of any state. If the operator is the energy of something, the motion that it drives acts on the state nearly like a phase. -/
namespace Applied
open Filter Topology Asymptotics Polynomial
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable instance : CStarAlgebra (H →L[ℂ] H) where

/-- A function of a symmetric operator. -/
noncomputable def apply (f : ℝ → ℂ) (C : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun z : ℂ => f z.re) C

section one
variable {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (hn : ‖C‖ ≤ 1)
include hC hn

theorem values {z : ℂ} (hz : z ∈ spectrum ℂ C) : z = z.re ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have r : z = z.re := hC.mem_spectrum_eq_re hz
  refine ⟨r, abs_le.mp ?_⟩
  obtain h | h := subsingleton_or_nontrivial (H →L[ℂ] H)
  · rw [spectrum.of_subsingleton] at hz
    exact hz.elim
  · exact (Complex.abs_re_le_norm z).trans ((spectrum.norm_le_norm_of_mem hz).trans hn)

omit hC [CompleteSpace H] in
theorem steady (v : H) : ‖C v‖ ≤ ‖v‖ := by simpa using C.le_of_opNorm_le hn v

end one

omit [CompleteSpace H] in
/-- For a polynomial the error grows at most by a fixed factor. -/
theorem polynomial (p : ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ C : H →L[ℂ] H, ‖C‖ ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ v, ‖aeval C p v - p.eval (x : ℂ) • v‖ ≤ K * ‖C v - (x : ℂ) • v‖ := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun C _ x _ v => by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add p q hp hq =>
    obtain ⟨K, K0, hK⟩ := hp
    obtain ⟨L, L0, hL⟩ := hq
    refine ⟨K + L, by positivity, fun C hC x hx v => ?_⟩
    have e : aeval C (p + q) v - (p + q).eval (x : ℂ) • v = (aeval C p v - p.eval (x : ℂ) • v) + (aeval C q v - q.eval (x : ℂ) • v) := by
      rw [map_add, eval_add, add_smul, ContinuousLinearMap.add_apply]; abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hK C hC x hx v) (hL C hC x hx v))
  | monomial n a h =>
    obtain ⟨K, K0, hK⟩ := h
    refine ⟨K + ‖a‖, by positivity, fun B hB x hx v => ?_⟩
    have e : aeval B (C a * X ^ (n + 1)) v - (C a * X ^ (n + 1)).eval (x : ℂ) • v = B (aeval B (C a * X ^ n) v - (C a * X ^ n).eval (x : ℂ) • v) + (C a * X ^ n).eval (x : ℂ) • (B v - (x : ℂ) • v) := by
      have t : aeval B (C a * X ^ (n + 1)) v = B (aeval B (C a * X ^ n) v) := by
        rw [pow_succ', mul_left_comm, map_mul, aeval_X]
        rfl
      rw [t, map_sub, map_smul, smul_sub, smul_smul]
      simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
      rw [show a * ((x : ℂ) ^ n * x) = a * (x : ℂ) ^ n * x by ring]
      abel
    have s : ‖(C a * X ^ n).eval (x : ℂ)‖ ≤ ‖a‖ := by
      simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((steady hB _).trans (hK B hB x hx v)) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right s (norm_nonneg _)

/-- A continuous function with complex values is near to a polynomial. -/
theorem near_polynomial {f : ℝ → ℂ} (hf : Continuous f) {η : ℝ} (η0 : 0 < η) : ∃ p : ℂ[X], ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ) - f x‖ ≤ η := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => (f x).re) (Complex.continuous_re.comp hf).continuousOn (η / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => (f x).im) (Complex.continuous_im.comp hf).continuousOn (η / 2) (by positivity)
  refine ⟨p.map Complex.ofRealHom + C Complex.I * q.map Complex.ofRealHom, fun x hx => ?_⟩
  have e : (p.map Complex.ofRealHom + C Complex.I * q.map Complex.ofRealHom).eval (x : ℂ) - f x = ((p.eval x - (f x).re : ℝ) : ℂ) + Complex.I * ((q.eval x - (f x).im : ℝ) : ℂ) := by
    have a : ∀ r : ℝ[X], (r.map Complex.ofRealHom).eval (x : ℂ) = ((r.eval x : ℝ) : ℂ) := fun r => by
      rw [show (x : ℂ) = Complex.ofRealHom x from rfl, eval_map, eval₂_at_apply]; rfl
    rw [eval_add, eval_mul, eval_C, a, a]
    nth_rewrite 1 [← Complex.re_add_im (f x)]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  have := (hp x hx).le
  have := (hq x hx).le
  simp only [Real.norm_eq_abs]
  linarith

/-- **Functions of a sharp operator are sharp**, evenly for all operators, numbers and states. -/
theorem sharp {f : ℝ → ℂ} (hf : Continuous f) {η : ℝ} (η0 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ C : H →L[ℂ] H, IsSelfAdjoint C → ‖C‖ ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ v, ‖C v - (x : ℂ) • v‖ ≤ δ * ‖v‖ → ‖apply f C v - f x • v‖ ≤ η * ‖v‖ := by
  obtain ⟨p, hp⟩ := near_polynomial hf (η := η / 3) (by positivity)
  obtain ⟨K, K0, hK⟩ := polynomial (H := H) p
  refine ⟨η / (3 * (K + 1)), by positivity, fun C hC hn x hx v hv => ?_⟩
  have fc : Continuous fun z : ℂ => f z.re := hf.comp Complex.continuous_re
  have a : ‖apply f C - aeval C p‖ ≤ η / 3 := by
    rw [apply, ← cfc_polynomial p C hC.isStarNormal, ← cfc_sub (fun z : ℂ => f z.re) p.eval C fc.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun z hz => ?_
    obtain ⟨r, m⟩ := values hC hn hz
    rw [norm_sub_rev]
    nth_rewrite 1 [r]
    exact hp _ m
  have e : apply f C v - f x • v = (apply f C - aeval C p) v + (aeval C p v - p.eval (x : ℂ) • v) + (p.eval (x : ℂ) - f x) • v := by
    rw [ContinuousLinearMap.sub_apply, sub_smul]; abel
  rw [e]
  have b := (hK C hn x hx v).trans (mul_le_mul_of_nonneg_left hv K0)
  have b' : K * (η / (3 * (K + 1)) * ‖v‖) ≤ η / 3 * ‖v‖ := by
    have : K * (η / (3 * (K + 1))) ≤ η / 3 := by
      rw [show K * (η / (3 * (K + 1))) = η / 3 * (K / (K + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have c : ‖(p.eval (x : ℂ) - f x) • v‖ ≤ η / 3 * ‖v‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hp x (abs_le.mp hx)) (norm_nonneg _)
  refine (norm_add₃_le).trans ?_
  have := (apply f C - aeval C p).le_of_opNorm_le a v
  linarith

/-- **A function whose values have the size one keeps the length of every state.** -/
theorem keeps {f : ℝ → ℂ} (hf : Continuous f) (h1 : ∀ x, ‖f x‖ = 1) {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (v : H) : ‖apply f C v‖ = ‖v‖ := by
  have fc : ContinuousOn (fun z : ℂ => f z.re) (spectrum ℂ C) := (hf.comp Complex.continuous_re).continuousOn
  have u : star (apply f C) * apply f C = 1 := by
    rw [apply, ← cfc_star, ← cfc_mul (fun z : ℂ => star (f z.re)) (fun z : ℂ => f z.re) C (continuous_star.comp_continuousOn fc) fc]
    rw [show (fun z : ℂ => star (f z.re) * f z.re) = fun _ => 1 from funext fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num]
    exact cfc_const_one ℂ C hC.isStarNormal
  have i : ⟪apply f C v, apply f C v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    change ⟪v, (star (apply f C) * apply f C) v⟫_ℂ = _
    rw [u]; rfl
  rw [@norm_eq_sqrt_re_inner ℂ, i, ← @norm_eq_sqrt_re_inner ℂ]

/-- The same for states that belong to a scale. -/
theorem little {f : ℝ → ℂ} (hf : Continuous f) {l : Filter ℝ} {C : ℝ → H →L[ℂ] H} (hC : ∀ c, IsSelfAdjoint (C c)) (hn : ∀ c, ‖C c‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) {v : ℝ → H} (h : (fun c => C c (v c) - (x : ℂ) • v c) =o[l] v) : (fun c => apply f (C c) (v c) - f x • v c) =o[l] v := by
  refine isLittleO_iff.mpr fun η η0 => ?_
  obtain ⟨δ, δ0, s⟩ := sharp (H := H) hf η0
  filter_upwards [isLittleO_iff.mp h δ0] with c hc using s (C c) (hC c) (hn c) x hx (v c) hc

section motion
/-- The motion that the energy operator `R` drives in the time `θ`. -/
noncomputable def drive (θ : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H := NormedSpace.exp ℂ ((-(θ : ℂ) * Complex.I) • R)

section drive
variable {A : H →L[ℂ] H} (hA : star A = -A)
include hA

/-- A motion keeps all lengths. -/
theorem exp_keeps (v : H) : ‖NormedSpace.exp ℂ A v‖ = ‖v‖ := by
  have u : star (NormedSpace.exp ℂ A) * NormedSpace.exp ℂ A = 1 := by
    rw [NormedSpace.star_exp, hA, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl A)), neg_add_cancel, NormedSpace.exp_zero]
  have i : ⟪NormedSpace.exp ℂ A v, NormedSpace.exp ℂ A v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    change ⟪v, (star (NormedSpace.exp ℂ A) * NormedSpace.exp ℂ A) v⟫_ℂ = _
    rw [u]; rfl
  rw [@norm_eq_sqrt_re_inner ℂ, i, ← @norm_eq_sqrt_re_inner ℂ]

/-- A motion does not lead farther than its speed allows. -/
theorem exp_near (v : H) : ‖NormedSpace.exp ℂ A v - v‖ ≤ ‖A v‖ := by
  let E : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp ℂ (s • A) v) (NormedSpace.exp ℂ (s • A) (A v)) s := fun s => by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) A s
    rw [NormedSpace.exp_eq_exp ℝ ℂ] at this
    exact E.hasFDerivAt.comp_hasDerivAt s this
  have sk : ∀ s : ℝ, star (s • A) = -(s • A) := fun s => by rw [star_smul, hA, smul_neg]; rfl
  have b := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => NormedSpace.exp ℂ (s • A) v) (C := ‖A v‖) (fun s _ => (d s).hasDerivWithinAt) fun s _ => (exp_keeps (sk s) _).le
  simpa [NormedSpace.exp_zero] using b
end drive

theorem drive_skew {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (θ : ℝ) : star ((-(θ : ℂ) * Complex.I) • R) = -((-(θ : ℂ) * Complex.I) • R) := by
  rw [star_smul, hR.star_eq, ← neg_smul]
  congr 1
  simp

theorem drive_keeps {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (θ : ℝ) (v : H) : ‖drive θ R v‖ = ‖v‖ := exp_keeps (drive_skew hR θ) v

/-- **If the energy is nearly the number `x`, the motion is nearly a phase.** -/
theorem drive_near {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (θ x : ℝ) (v : H) : ‖drive θ R v - Complex.exp (-(θ : ℂ) * Complex.I * x) • v‖ ≤ |θ| * ‖R v - (x : ℂ) • v‖ := by
  let R' : H →L[ℂ] H := R - (x : ℂ) • 1
  have hR' : IsSelfAdjoint R' := hR.sub (by
    rw [IsSelfAdjoint, star_smul, star_one]
    congr 1
    exact Complex.conj_ofReal x)
  have e : drive θ R = Complex.exp (-(θ : ℂ) * Complex.I * x) • NormedSpace.exp ℂ ((-(θ : ℂ) * Complex.I) • R') := by
    have s : (-(θ : ℂ) * Complex.I) • R = algebraMap ℂ (H →L[ℂ] H) (-(θ : ℂ) * Complex.I * x) + (-(θ : ℂ) * Complex.I) • R' := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]; abel
    rw [drive, s, NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Complex.exp_eq_exp_ℂ]
  have n : ‖Complex.exp (-(θ : ℂ) * Complex.I * x)‖ = 1 := by
    rw [show -(θ : ℂ) * Complex.I * x = ((-(θ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [e, ContinuousLinearMap.smul_apply, ← smul_sub, norm_smul, n, one_mul]
  refine (exp_near (drive_skew hR' θ) v).trans (le_of_eq ?_)
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rfl
end motion

#print axioms values
#print axioms steady
#print axioms polynomial
#print axioms near_polynomial
#print axioms sharp
#print axioms keeps
#print axioms little
#print axioms exp_keeps
#print axioms exp_near
#print axioms drive_skew
#print axioms drive_keeps
#print axioms drive_near
end Applied
