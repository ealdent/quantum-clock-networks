import Solve
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/- **The width of a packet along a classical path.**

The matrix `M` of the widths obeys an equation with a square in it, `M' = -M η M - J`. It is the quotient `B A⁻¹` of two matrices that obey linear equations, `A' = η B` and `B' = -J A`. So it exists for all times, and a quantity that does not change keeps its imaginary part positive (`widths`). This is the method of Hagedorn. The packet keeps its norm (`keeps`). -/
namespace Widths
open Matrix Set

section Ring
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The two linear equations `a' = D b`, `b' = -K a` have a solution for all times with any start. -/
theorem pair (D : R) {K : ℝ → R} (cont : Continuous K) (a₀ b₀ : R) :
    ∃ a b : ℝ → R, a 0 = a₀ ∧ b 0 = b₀ ∧ (∀ s, HasDerivAt a (D * b s) s) ∧ ∀ s, HasDerivAt b (-(K s * a s)) s := by
  let A : ℝ → R × R →L[ℝ] R × R := fun t =>
    ((ContinuousLinearMap.mul ℝ R D).comp (ContinuousLinearMap.snd ℝ R R)).prod (-((ContinuousLinearMap.mul ℝ R (K t)).comp (ContinuousLinearMap.fst ℝ R R)))
  have h : ∀ u, Continuous fun t => A t u := fun u => by
    show Continuous fun t => (D * u.2, -(K t * u.1))
    fun_prop
  obtain ⟨y, y0, hy⟩ := Solve.exists_start h (a₀, b₀)
  refine ⟨fun s => (y s).1, fun s => (y s).2, by simp only [y0], by simp only [y0], fun s => ?_, fun s => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ R R).hasFDerivAt.comp_hasDerivAt s (hy s)
  · exact (ContinuousLinearMap.snd ℝ R R).hasFDerivAt.comp_hasDerivAt s (hy s)

omit [CompleteSpace R] in
/-- If `L` turns products around and leaves `D` and `K` as they are, then `L a * b - L b * a` does not change. -/
theorem kept {D : R} {K a b : ℝ → R} (L : R →L[ℝ] R) (anti : ∀ x y, L (x * y) = L y * L x) (hD : L D = D) (hK : ∀ s, L (K s) = K s)
    (ha : ∀ s, HasDerivAt a (D * b s) s) (hb : ∀ s, HasDerivAt b (-(K s * a s)) s) (s : ℝ) :
    L (a s) * b s - L (b s) * a s = L (a 0) * b 0 - L (b 0) * a 0 := by
  have d : ∀ s, HasDerivAt (fun s => L (a s) * b s - L (b s) * a s) 0 s := fun s => by
    have la : HasDerivAt (fun s => L (a s)) (L (D * b s)) s := L.hasFDerivAt.comp_hasDerivAt s (ha s)
    have lb : HasDerivAt (fun s => L (b s)) (L (-(K s * a s))) s := L.hasFDerivAt.comp_hasDerivAt s (hb s)
    refine ((la.mul (hb s)).sub (lb.mul (ha s))).congr_deriv ?_
    rw [map_neg, anti, anti, hD, hK]; noncomm_ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0

/-- The quotient `b a⁻¹` obeys the equation with the square. -/
theorem quotient {D : R} {K a b : ℝ → R} (unit : ∀ s, IsUnit (a s))
    (ha : ∀ s, HasDerivAt a (D * b s) s) (hb : ∀ s, HasDerivAt b (-(K s * a s)) s) (s : ℝ) :
    HasDerivAt (fun s => b s * Ring.inverse (a s)) (-(b s * Ring.inverse (a s) * D * (b s * Ring.inverse (a s))) - K s) s := by
  obtain ⟨u, hu⟩ := unit s
  have i := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at i
  refine ((hb s).mul (i.comp_hasDerivAt s (ha s))).congr_deriv ?_
  have one : a s * Ring.inverse (a s) = 1 := Ring.mul_inverse_cancel _ (unit s)
  have e : (↑u⁻¹ : R) = Ring.inverse (a s) := by rw [← hu, Ring.inverse_unit]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, e, Function.comp_apply]
  rw [neg_mul, mul_assoc (K s), one]; noncomm_ring

end Ring

/-- A number that grows at a given complex rate exists for all times and is never zero. -/
theorem factor {f : ℝ → ℂ} (cont : Continuous f) : ∃ c : ℝ → ℂ, c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ ∀ s, HasDerivAt c (f s * c s) s := by
  have sol : ∀ g : ℝ → ℂ, Continuous g → ∃ c : ℝ → ℂ, c 0 = 1 ∧ ∀ s, HasDerivAt c (g s * c s) s := fun g hg =>
    Solve.exists_start (A := fun t => ContinuousLinearMap.mul ℝ ℂ (g t)) (fun u => by show Continuous fun t => g t * u; fun_prop) 1
  obtain ⟨c, c0, hc⟩ := sol f cont
  obtain ⟨d, d0, hd⟩ := sol (fun s => -f s) cont.neg
  have h : ∀ s, HasDerivAt (fun s => c s * d s) 0 s := fun s => ((hc s).mul (hd s)).congr_deriv (by ring)
  refine ⟨c, c0, fun s z => ?_, hc⟩
  have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s 0
  simp [z, c0, d0] at this

section Matrices
variable {ι : Type*} [Fintype ι]

/-- For a symmetric matrix, the imaginary part of `v* M v` is the sum of the values at the real and at the imaginary part of `v`. -/
theorem parts {M : Matrix ι ι ℂ} (even : ∀ i j, M i j = M j i) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = (∑ i, ∑ j, (v i).re * (M i j).im * (v j).re) + ∑ i, ∑ j, (v i).im * (M i j).im * (v j).im := by
  have swap : ∑ i, ∑ j, (v i).re * (M i j).re * (v j).im = ∑ i, ∑ j, (v i).im * (M i j).re * (v j).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [even j i]; ring
  have e : (star v ⬝ᵥ (M *ᵥ v)).im = ((∑ i, ∑ j, (v i).re * (M i j).im * (v j).re) + ∑ i, ∑ j, (v i).im * (M i j).im * (v j).im)
      + ((∑ i, ∑ j, (v i).re * (M i j).re * (v j).im) - ∑ i, ∑ j, (v i).im * (M i j).re * (v j).re) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e, swap, sub_self, add_zero]

/-- A symmetric matrix whose imaginary part is positive at real vectors has it positive at complex vectors. -/
theorem positive {M : Matrix ι ι ℂ} (even : ∀ i j, M i j = M j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M i j).im * x j)
    {v : ι → ℂ} (v0 : v ≠ 0) : 0 < (star v ⬝ᵥ (M *ᵥ v)).im := by
  have weak : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, x i * (M i j).im * x j := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (wide x h).le
  rw [parts even]
  by_cases h : (fun i => (v i).re) = 0
  · have : (fun i => (v i).im) ≠ 0 := fun k => v0 (funext fun i => Complex.ext (congrFun h i) (congrFun k i))
    exact add_pos_of_nonneg_of_pos (weak fun i => (v i).re) (wide _ this)
  · exact add_pos_of_pos_of_nonneg (wide _ h) (weak fun i => (v i).im)

/-- The imaginary part of `(A v)* (B v)` is fixed by `Aᴴ B - Bᴴ A`. -/
theorem carried {A B M : Matrix ι ι ℂ} (h : Aᴴ * B - Bᴴ * A = M - Mᴴ) (v : ι → ℂ) :
    (star (A *ᵥ v) ⬝ᵥ (B *ᵥ v)).im = (star v ⬝ᵥ (M *ᵥ v)).im := by
  have e := congrArg (fun N : Matrix ι ι ℂ => (star v ⬝ᵥ (N *ᵥ v)).im) h
  have flip : ∀ P Q : ι → ℂ, (star P ⬝ᵥ Q).im = -(star Q ⬝ᵥ P).im := fun P Q => by
    simp only [dotProduct, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have move : ∀ P Q : Matrix ι ι ℂ, star v ⬝ᵥ ((Pᴴ * Q) *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) := fun P Q => by
    rw [star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have back : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (M *ᵥ v) ⬝ᵥ v := by rw [star_mulVec, dotProduct_mulVec]
  simp only [sub_mulVec, dotProduct_sub, Complex.sub_im, move, back] at e
  rw [flip (B *ᵥ v), flip (M *ᵥ v)] at e
  linarith

/-- On a bounded stretch of time a positive form that changes continuously stays above a fixed positive form. -/
theorem floor {N : ℝ → ι → ι → ℝ} (cont : ∀ i j, Continuous fun s => N s i j) (pos : ∀ s, ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * N s i j * x j) (T : ℝ) :
    ∃ m, 0 < m ∧ ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * N s i j * x j := by
  let q : ℝ × (ι → ℝ) → ℝ := fun p => ∑ i, ∑ j, p.2 i * N p.1 i j * p.2 j
  have cq : Continuous q := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (((continuous_apply i).comp continuous_snd).mul ((cont i j).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  have compact : IsCompact (Icc 0 T ×ˢ Metric.sphere (0 : ι → ℝ) 1) := isCompact_Icc.prod (isCompact_sphere _ _)
  have low : ∃ k, 0 < k ∧ ∀ s ∈ Icc 0 T, ∀ y : ι → ℝ, ‖y‖ = 1 → k ≤ q (s, y) := by
    rcases (Icc 0 T ×ˢ Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s hs y hy => ?_⟩
      have : (s, y) ∈ Icc 0 T ×ˢ Metric.sphere (0 : ι → ℝ) 1 := ⟨hs, by simpa using hy⟩
      rw [h] at this; exact this.elim
    · obtain ⟨p, hp, least⟩ := compact.exists_isMinOn h cq.continuousOn
      have n1 : ‖p.2‖ = 1 := by simpa using hp.2
      refine ⟨q p, pos p.1 p.2 fun z => ?_, fun s hs y hy => least (show (s, y) ∈ _ from ⟨hs, by simpa using hy⟩)⟩
      rw [z, norm_zero] at n1; exact zero_ne_one n1
  obtain ⟨k, k0, hk⟩ := low
  refine ⟨k / (Fintype.card ι + 1), by positivity, fun s hs x => ?_⟩
  by_cases x0 : x = 0
  · simp [x0]
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr x0
  have one := hk s hs (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  have scale : q (s, ‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * ∑ i, ∑ j, x i * N s i j * x j := by
    simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [scale, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at one
  have sq : ∑ i, x i ^ 2 ≤ (Fintype.card ι + 1) * ‖x‖ ^ 2 := by
    have : ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [sq_nonneg ‖x‖]
  refine le_trans ?_ one
  calc k / (Fintype.card ι + 1) * ∑ i, x i ^ 2 ≤ k / (Fintype.card ι + 1) * ((Fintype.card ι + 1) * ‖x‖ ^ 2) := by gcongr
    _ = k * ‖x‖ ^ 2 := by field_simp

variable [DecidableEq ι]

/-- The matrix `A` of the linear equations can be inverted. -/
theorem invertible {A B M : Matrix ι ι ℂ} (even : ∀ i j, M i j = M j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M i j).im * x j)
    (h : Aᴴ * B - Bᴴ * A = M - Mᴴ) : IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro z
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr z
  have p := positive even wide v0
  rw [← carried h, hv] at p
  simp at p

/-- The quotient `B A⁻¹` is symmetric. -/
theorem symmetric {A B : Matrix ι ι ℂ} (unit : IsUnit A) (h : Aᵀ * B = Bᵀ * A) : (B * A⁻¹)ᵀ = B * A⁻¹ := by
  have d : IsUnit A.det := (isUnit_iff_isUnit_det A).mp unit
  have dt : IsUnit (Aᵀ).det := by rwa [det_transpose]
  rw [transpose_mul, transpose_nonsing_inv]
  calc (Aᵀ)⁻¹ * Bᵀ = (Aᵀ)⁻¹ * (Bᵀ * A * A⁻¹) := by rw [mul_nonsing_inv_cancel_right _ _ d]
    _ = B * A⁻¹ := by rw [← h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ dt]

/-- The quotient `B A⁻¹` has a positive imaginary part. -/
theorem above {A B M : Matrix ι ι ℂ} (even : ∀ i j, M i j = M j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M i j).im * x j)
    (h : Aᴴ * B - Bᴴ * A = M - Mᴴ) (sym : ∀ i j, (B * A⁻¹) i j = (B * A⁻¹) j i) {x : ι → ℝ} (x0 : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * ((B * A⁻¹) i j).im * x j := by
  have d : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (invertible even wide h)
  let w : ι → ℂ := fun i => (x i : ℂ)
  let v : ι → ℂ := A⁻¹ *ᵥ w
  have av : A *ᵥ v = w := by rw [mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec]
  have v0 : v ≠ 0 := fun z => x0 (funext fun i => by
    have := congrFun av i
    rw [z, mulVec_zero] at this
    simpa [w] using this.symm)
  have p := positive even wide v0
  rw [← carried h, av, mulVec_mulVec, parts sym] at p
  simpa [w] using p

end Matrices

section Solution
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator

/-- Matrices that obey the two linear equations, with the two quantities that do not change. -/
theorem linear (η : ι → ℝ) {J : ℝ → ι → ι → ℝ} (cont : ∀ i j, Continuous fun s => J s i j) (even : ∀ s i j, J s i j = J s j i)
    (M₀ : Matrix ι ι ℂ) (even₀ : M₀ᵀ = M₀) :
    ∃ A B : ℝ → Matrix ι ι ℂ, A 0 = 1 ∧ B 0 = M₀ ∧ (∀ s, HasDerivAt A (diagonal (fun i => (η i : ℂ)) * B s) s) ∧
      (∀ s, HasDerivAt B (-((Matrix.of fun i j => (J s i j : ℂ)) * A s)) s) ∧
      (∀ s, (A s)ᴴ * B s - (B s)ᴴ * A s = M₀ - M₀ᴴ) ∧ ∀ s, (A s)ᵀ * B s = (B s)ᵀ * A s := by
  have ck : Continuous fun s => (Matrix.of fun i j => (J s i j : ℂ) : Matrix ι ι ℂ) :=
    continuous_matrix fun i j => Complex.continuous_ofReal.comp (cont i j)
  obtain ⟨A, B, A0, B0, hA, hB⟩ := pair (diagonal fun i => (η i : ℂ)) ck 1 M₀
  let star' : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := conjTranspose, map_add' := conjTranspose_add, map_smul' := fun r X => by ext; simp }
  let turn : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := transpose, map_add' := transpose_add, map_smul' := fun r X => transpose_smul r X }
  refine ⟨A, B, A0, B0, hA, hB, fun s => ?_, fun s => ?_⟩
  · have := kept (LinearMap.toContinuousLinearMap star') (fun x y => conjTranspose_mul x y)
      (show (diagonal fun i => (η i : ℂ))ᴴ = _ by rw [diagonal_conjTranspose]; congr 1; ext i; simp)
      (fun s => show (Matrix.of fun i j => (J s i j : ℂ))ᴴ = _ by ext i j; simp [even s j i]) hA hB s
    rw [A0, B0] at this
    refine this.trans ?_
    show (1 : Matrix ι ι ℂ)ᴴ * M₀ - M₀ᴴ * 1 = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · have := kept (LinearMap.toContinuousLinearMap turn) (fun x y => transpose_mul x y)
      (show (diagonal fun i => (η i : ℂ))ᵀ = _ from diagonal_transpose _)
      (fun s => show (Matrix.of fun i j => (J s i j : ℂ))ᵀ = _ by ext i j; simp [even s j i]) hA hB s
    rw [A0, B0] at this
    refine sub_eq_zero.mp (this.trans ?_)
    show (1 : Matrix ι ι ℂ)ᵀ * M₀ - M₀ᵀ * 1 = _
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, even₀, sub_self]

omit [DecidableEq ι] in
/-- If a matrix has a slope, each of its entries has the slope's entry. -/
theorem entry {F : ℝ → Matrix ι ι ℂ} {F' : Matrix ι ι ℂ} {s : ℝ} (h : HasDerivAt F F' s) (i j : ι) : HasDerivAt (fun s => F s i j) (F' i j) s :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt s h

/-- The matrix of the widths exists for all times, is symmetric, and its imaginary part stays positive. -/
theorem shape (η : ι → ℝ) {J : ℝ → ι → ι → ℝ} (cont : ∀ i j, Continuous fun s => J s i j) (even : ∀ s i j, J s i j = J s j i)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M : ℝ → ι → ι → ℂ, M 0 = M₀ ∧ (∀ s i j, M s i j = M s j i) ∧
      (∀ s i j, HasDerivAt (fun s => M s i j) (-(∑ k, M s i k * η k * M s k j) - J s i j) s) ∧
      ∀ s, ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M s i j).im * x j := by
  obtain ⟨A, B, A0, B0, hA, hB, h, t⟩ := linear η cont even (Matrix.of M₀) (by ext i j; exact even₀ j i)
  have unit : ∀ s, IsUnit (A s) := fun s => invertible (M := Matrix.of M₀) even₀ wide (h s)
  have sym : ∀ s i j, (B s * (A s)⁻¹) i j = (B s * (A s)⁻¹) j i := fun s i j => congrFun (congrFun (symmetric (unit s) (t s)) j) i
  refine ⟨fun s => B s * (A s)⁻¹, ?_, sym, fun s i j => ?_, fun s x x0 => above (M := Matrix.of M₀) even₀ wide (h s) (sym s) x0⟩
  · show B 0 * (A 0)⁻¹ = M₀
    rw [A0, B0, inv_one, Matrix.mul_one]; rfl
  · have q := quotient unit hA hB s
    simp only [← nonsing_inv_eq_ringInverse] at q
    refine (entry q i j).congr_deriv ?_
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply]

end Solution

/-- **The widths of a packet exist for all times.** The matrix of the widths starts at any symmetric `M₀` with positive imaginary part. It obeys its equation for all times, before and after the start, with the factor `c`
    in front of the packet. It stays symmetric, `c` is never zero, and on each bounded stretch of time the packet is narrower than a fixed one. The signs of the metric `η` do not matter. -/
theorem widths {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ι → ℝ) {J : ℝ → ι → ι → ℝ}
    (cont : ∀ i j, Continuous fun s => J s i j) (even : ∀ s i j, J s i j = J s j i)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i)
    (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ), M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧
      (∀ s i j, M s i j = M s j i) ∧
      (∀ s i j, HasDerivAt (fun s => M s i j) (-(∑ k, M s i k * η k * M s k j) - J s i j) s) ∧
      (∀ s, HasDerivAt c (-(1 / 2) * (∑ i, (η i : ℂ) * M s i i) * c s) s) ∧
      ∀ T, ∃ m, 0 < m ∧ ∀ s ∈ Set.Icc 0 T, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j := by
  obtain ⟨M, M0, sym, hM, pos⟩ := shape η cont even even₀ wide
  have cM : ∀ i j, Continuous fun s => M s i j := fun i j => continuous_iff_continuousAt.mpr fun s => (hM s i j).continuousAt
  obtain ⟨c, c0, cn, hc⟩ := factor (f := fun s => -(1 / 2) * ∑ i, (η i : ℂ) * M s i i)
    (continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_const.mul (cM i i)))
  exact ⟨M, c, M0, c0, cn, sym, hM, hc, floor (fun i j => Complex.continuous_im.comp (cM i j)) pos⟩

section Norm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The slope of a determinant: change one column at a time. -/
theorem slope {F : ℝ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ} {s : ℝ} (h : ∀ i j, HasDerivAt (fun s => F s i j) (G i j) s) :
    HasDerivAt (fun s => (F s).det) ((F s).adjugate * G).trace s := by
  have e : ((F s).adjugate * G).trace = ∑ p : Equiv.Perm ι, ((Equiv.Perm.sign p : ℤ) : ℝ) * ∑ i, (∏ j ∈ Finset.univ.erase i, F s (p j) j) * G (p i) i := by
    have col : ∀ i, ((F s).adjugate * G) i i = ((F s).updateCol i fun k => G k i).det := fun i => by
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
    simp only [trace, diag_apply, col, det_apply', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj => updateCol_ne (Finset.ne_of_mem_erase hj)
  rw [e]
  simp only [det_apply']
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.const_mul _ ?_
  simpa only [smul_eq_mul] using HasDerivAt.fun_finset_prod (u := Finset.univ) fun i _ => h (p i) i

/-- **The packet keeps its norm.** The norm of the packet is a fixed number times `‖c‖ / (det Im M)^(1/4)`. For any widths and any factor that obey the two equations, `‖c‖ ^ 4` grows exactly as `det Im M` does. -/
theorem keeps (η : ι → ℝ) {J : ℝ → ι → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} (c0 : c 0 = 1) (cn : ∀ s, c s ≠ 0)
    (hM : ∀ s i j, HasDerivAt (fun s => M s i j) (-(∑ k, M s i k * η k * M s k j) - J s i j) s)
    (hc : ∀ s, HasDerivAt c (-(1 / 2) * (∑ i, (η i : ℂ) * M s i i) * c s) s) (s : ℝ) :
    ‖c s‖ ^ 4 * (Matrix.of fun i j => (M 0 i j).im).det = (Matrix.of fun i j => (M s i j).im).det := by
  let N : ℝ → Matrix ι ι ℝ := fun s => Matrix.of fun i j => (M s i j).im
  let P : ℝ → Matrix ι ι ℝ := fun s => Matrix.of fun i j => (M s i j).re
  let E : Matrix ι ι ℝ := diagonal η
  let r : ℝ → ℝ := fun s => ∑ i, η i * (M s i i).re
  have tr : ∀ s, (E * P s).trace = r s := fun s => by simp [trace, E, P, r, diagonal_mul]
  have hN : ∀ s i j, HasDerivAt (fun s => N s i j) ((-(P s * E * N s) - N s * E * P s) i j) s := fun s i j => by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hM s i j)
    refine this.congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.neg_im, Complex.im_sum, Complex.ofReal_im, sub_zero, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply (M := _ * _), E, mul_diagonal, P, N, Matrix.of_apply]
    rw [← neg_add', ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hD : ∀ s, HasDerivAt (fun s => (N s).det) (-2 * r s * (N s).det) s := fun s => by
    refine (slope (hN s)).congr_deriv ?_
    have a : ((N s).adjugate * (P s * E * N s)).trace = (N s).det * r s := by
      rw [trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_mul_comm, tr, smul_eq_mul]
    have b : ((N s).adjugate * (N s * E * P s)).trace = (N s).det * r s := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, tr, smul_eq_mul]
    rw [Matrix.mul_sub, Matrix.mul_neg, trace_sub, trace_neg, a, b]; ring
  have hq : ∀ s, HasDerivAt (fun s => Complex.normSq (c s)) (-r s * Complex.normSq (c s)) s := fun s => by
    have x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hc s)
    have y := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hc s)
    have z : (∑ i, (η i : ℂ) * M s i i).re = r s := by simp [r, Complex.re_sum]
    refine ((x.mul x).add (y.mul y)).congr_deriv ?_
    have half : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [half]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, z, Complex.normSq_apply]
    ring
  have q0 : ∀ s, Complex.normSq (c s) ^ 2 ≠ 0 := fun s => pow_ne_zero 2 (Complex.normSq_pos.mpr (cn s)).ne'
  have flat : ∀ s, HasDerivAt (fun s => (N s).det / Complex.normSq (c s) ^ 2) 0 s := fun s => by
    refine ((hD s).div ((hq s).pow 2) (q0 s)).congr_deriv ?_
    rw [div_eq_zero_iff]; left
    simp only [Pi.pow_apply]; push_cast; ring
  have same := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [c0, map_one, one_pow, div_one] at same
  rw [div_eq_iff (q0 s)] at same
  have four : ‖c s‖ ^ 4 = Complex.normSq (c s) ^ 2 := by rw [Complex.normSq_eq_norm_sq]; ring
  rw [four, mul_comm]; exact same.symm

end Norm

#print axioms pair
#print axioms kept
#print axioms quotient
#print axioms factor
#print axioms parts
#print axioms positive
#print axioms carried
#print axioms floor
#print axioms invertible
#print axioms symmetric
#print axioms above
#print axioms linear
#print axioms entry
#print axioms shape
#print axioms widths
#print axioms slope
#print axioms keeps
end Widths
