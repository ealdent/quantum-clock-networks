import Widths

/- **The width of a wave packet under any Hamilton function.**

A packet moves under a Hamilton function with the real second slopes `P` (momentum and momentum), `U` (momentum and place) and `S` (place and place). The matrix of its widths obeys `M' = -S - Uᵀ M - M U - M P M`.

**What is proved** (`any_widths`). For every start with a positive imaginary part there is a solution for all times, and its imaginary part stays positive. The solution is the quotient `B A⁻¹` of two matrices that obey linear equations, `A' = U A + P B` and `B' = -S A - Uᵀ B`, so it exists for all times. -/
namespace Anywidths
open Matrix Set

section Ring
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The two linear equations `a' = U a + P b`, `b' = -S a - V b` have a solution for all times with any start. -/
theorem pair [CompleteSpace R] {P U V S : ℝ → R} (cP : Continuous P) (cU : Continuous U) (cV : Continuous V) (cS : Continuous S) (a₀ b₀ : R) :
    ∃ a b : ℝ → R, a 0 = a₀ ∧ b 0 = b₀ ∧ (∀ s, HasDerivAt a (U s * a s + P s * b s) s) ∧ ∀ s, HasDerivAt b (-(S s * a s) - V s * b s) s := by
  let l : R → R × R →L[ℝ] R := fun x => (ContinuousLinearMap.mul ℝ R x).comp (ContinuousLinearMap.fst ℝ R R)
  let r : R → R × R →L[ℝ] R := fun x => (ContinuousLinearMap.mul ℝ R x).comp (ContinuousLinearMap.snd ℝ R R)
  let A : ℝ → R × R →L[ℝ] R × R := fun t => (l (U t) + r (P t)).prod (-l (S t) - r (V t))
  have h : ∀ u, Continuous fun t => A t u := fun u => by
    show Continuous fun t => (U t * u.1 + P t * u.2, -(S t * u.1) - V t * u.2)
    fun_prop
  obtain ⟨y, y0, hy⟩ := Solve.exists_start h (a₀, b₀)
  refine ⟨fun s => (y s).1, fun s => (y s).2, by simp only [y0], by simp only [y0], fun s => ?_, fun s => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ R R).hasFDerivAt.comp_hasDerivAt s (hy s)
  · exact (ContinuousLinearMap.snd ℝ R R).hasFDerivAt.comp_hasDerivAt s (hy s)

/-- If `L` turns products around, leaves `P` and `S` as they are and exchanges `U` and `V`, then `L a * b - L b * a` does not change. -/
theorem kept {P U V S a b : ℝ → R} (L : R →L[ℝ] R) (anti : ∀ x y, L (x * y) = L y * L x)
    (hP : ∀ s, L (P s) = P s) (hS : ∀ s, L (S s) = S s) (hU : ∀ s, L (U s) = V s) (hV : ∀ s, L (V s) = U s)
    (ha : ∀ s, HasDerivAt a (U s * a s + P s * b s) s) (hb : ∀ s, HasDerivAt b (-(S s * a s) - V s * b s) s) (s : ℝ) :
    L (a s) * b s - L (b s) * a s = L (a 0) * b 0 - L (b 0) * a 0 := by
  have d : ∀ s, HasDerivAt (fun s => L (a s) * b s - L (b s) * a s) 0 s := fun s => by
    have la : HasDerivAt (fun s => L (a s)) (L (U s * a s + P s * b s)) s := L.hasFDerivAt.comp_hasDerivAt s (ha s)
    have lb : HasDerivAt (fun s => L (b s)) (L (-(S s * a s) - V s * b s)) s := L.hasFDerivAt.comp_hasDerivAt s (hb s)
    refine ((la.mul (hb s)).sub (lb.mul (ha s))).congr_deriv ?_
    rw [map_add, map_sub, map_neg, anti, anti, anti, anti, hP, hS, hU, hV]; noncomm_ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0

/-- The quotient `b a⁻¹` obeys the equation with the square. -/
theorem quotient [CompleteSpace R] {P U V S a b : ℝ → R} (unit : ∀ s, IsUnit (a s))
    (ha : ∀ s, HasDerivAt a (U s * a s + P s * b s) s) (hb : ∀ s, HasDerivAt b (-(S s * a s) - V s * b s) s) (s : ℝ) :
    HasDerivAt (fun s => b s * Ring.inverse (a s))
      (-S s - V s * (b s * Ring.inverse (a s)) - b s * Ring.inverse (a s) * U s - b s * Ring.inverse (a s) * P s * (b s * Ring.inverse (a s))) s := by
  obtain ⟨u, hu⟩ := unit s
  have i := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at i
  refine ((hb s).mul (i.comp_hasDerivAt s (ha s))).congr_deriv ?_
  have one : a s * Ring.inverse (a s) = 1 := Ring.mul_inverse_cancel _ (unit s)
  have e : (↑u⁻¹ : R) = Ring.inverse (a s) := by rw [← hu, Ring.inverse_unit]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, e, Function.comp_apply]
  have x : (-(S s * a s) - V s * b s) * Ring.inverse (a s) = -S s - V s * (b s * Ring.inverse (a s)) := by
    rw [sub_mul, neg_mul, mul_assoc (S s), one, mul_one, mul_assoc]
  have y : Ring.inverse (a s) * (U s * a s + P s * b s) * Ring.inverse (a s) = Ring.inverse (a s) * U s + Ring.inverse (a s) * P s * (b s * Ring.inverse (a s)) := by
    rw [mul_add, add_mul, ← mul_assoc, mul_assoc _ (a s), one, mul_one]; simp only [mul_assoc]
  rw [x, y]; noncomm_ring

end Ring

section Solution
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator

/-- A real matrix, read as a complex one. -/
def lift (N : ι → ι → ℝ) : Matrix ι ι ℂ := Matrix.of fun i j => (N i j : ℂ)

omit [Fintype ι] [DecidableEq ι] in
/-- A real matrix whose entries change continuously changes continuously as a complex one. -/
theorem smooth {N : ℝ → ι → ι → ℝ} (cont : ∀ i j, Continuous fun s => N s i j) : Continuous fun s => lift (N s) :=
  continuous_matrix fun i j => Complex.continuous_ofReal.comp (cont i j)

/-- Matrices that obey the two linear equations, with the two quantities that do not change. -/
theorem linear {P U S : ℝ → ι → ι → ℝ}
    (cP : ∀ i j, Continuous fun s => P s i j) (cU : ∀ i j, Continuous fun s => U s i j) (cS : ∀ i j, Continuous fun s => S s i j)
    (evenP : ∀ s i j, P s i j = P s j i) (evenS : ∀ s i j, S s i j = S s j i) (M₀ : Matrix ι ι ℂ) (even₀ : M₀ᵀ = M₀) :
    ∃ A B : ℝ → Matrix ι ι ℂ, A 0 = 1 ∧ B 0 = M₀ ∧ (∀ s, HasDerivAt A (lift (U s) * A s + lift (P s) * B s) s) ∧
      (∀ s, HasDerivAt B (-(lift (S s) * A s) - (lift (U s))ᵀ * B s) s) ∧
      (∀ s, (A s)ᴴ * B s - (B s)ᴴ * A s = M₀ - M₀ᴴ) ∧ ∀ s, (A s)ᵀ * B s = (B s)ᵀ * A s := by
  obtain ⟨A, B, A0, B0, hA, hB⟩ := pair (smooth cP) (smooth cU) (V := fun s => (lift (U s))ᵀ) (smooth fun i j => cU j i) (smooth cS) 1 M₀
  let star' : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := conjTranspose, map_add' := conjTranspose_add, map_smul' := fun r X => by ext; simp }
  let turn : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := { toFun := transpose, map_add' := transpose_add, map_smul' := fun r X => transpose_smul r X }
  refine ⟨A, B, A0, B0, hA, hB, fun s => ?_, fun s => ?_⟩
  · have := kept (LinearMap.toContinuousLinearMap star') (fun x y => conjTranspose_mul x y)
      (fun s => show (lift (P s))ᴴ = _ by ext i j; simp [lift, evenP s j i])
      (fun s => show (lift (S s))ᴴ = _ by ext i j; simp [lift, evenS s j i])
      (fun s => show (lift (U s))ᴴ = (lift (U s))ᵀ by ext i j; simp [lift])
      (fun s => show (lift (U s))ᵀᴴ = _ by ext i j; simp [lift]) hA hB s
    rw [A0, B0] at this
    refine this.trans ?_
    show (1 : Matrix ι ι ℂ)ᴴ * M₀ - M₀ᴴ * 1 = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · have := kept (LinearMap.toContinuousLinearMap turn) (fun x y => transpose_mul x y)
      (fun s => show (lift (P s))ᵀ = _ by ext i j; simp [lift, evenP s j i])
      (fun s => show (lift (S s))ᵀ = _ by ext i j; simp [lift, evenS s j i])
      (fun s => rfl) (fun s => rfl) hA hB s
    rw [A0, B0] at this
    refine sub_eq_zero.mp (this.trans ?_)
    show (1 : Matrix ι ι ℂ)ᵀ * M₀ - M₀ᵀ * 1 = _
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, even₀, sub_self]

omit [DecidableEq ι] in
/-- The entries of the right side of the equation for the widths. -/
theorem entries (P U S : ι → ι → ℝ) (M : Matrix ι ι ℂ) (i j : ι) :
    (-lift S - (lift U)ᵀ * M - M * lift U - M * lift P * M) i j =
      -(S i j : ℂ) - ∑ k, (U k i : ℂ) * M k j - ∑ k, M i k * U k j - ∑ k, ∑ l, M i k * P k l * M l j := by
  have e : (M * lift P * M) i j = ∑ k, ∑ l, M i k * P k l * M l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul, lift, Matrix.of_apply]
    exact Finset.sum_comm
  rw [Matrix.sub_apply, e]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, lift, Matrix.of_apply]

/-- The matrix of the widths exists for all times, is symmetric, and its imaginary part stays positive. -/
theorem shape {P U S : ℝ → ι → ι → ℝ}
    (cP : ∀ i j, Continuous fun s => P s i j) (cU : ∀ i j, Continuous fun s => U s i j) (cS : ∀ i j, Continuous fun s => S s i j)
    (evenP : ∀ s i j, P s i j = P s j i) (evenS : ∀ s i j, S s i j = S s j i)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M : ℝ → ι → ι → ℂ, M 0 = M₀ ∧ (∀ s i j, M s i j = M s j i) ∧
      (∀ s i j, HasDerivAt (fun s => M s i j) (-(S s i j : ℂ) - ∑ k, (U s k i : ℂ) * M s k j - ∑ k, M s i k * U s k j - ∑ k, ∑ l, M s i k * P s k l * M s l j) s) ∧
      ∀ s, ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M s i j).im * x j := by
  obtain ⟨A, B, A0, B0, hA, hB, h, t⟩ := linear cP cU cS evenP evenS (Matrix.of M₀) (by ext i j; exact even₀ j i)
  have unit : ∀ s, IsUnit (A s) := fun s => Widths.invertible (M := Matrix.of M₀) even₀ wide (h s)
  have sym : ∀ s i j, (B s * (A s)⁻¹) i j = (B s * (A s)⁻¹) j i := fun s i j => congrFun (congrFun (Widths.symmetric (unit s) (t s)) j) i
  refine ⟨fun s => B s * (A s)⁻¹, ?_, sym, fun s i j => ?_, fun s x x0 => Widths.above (M := Matrix.of M₀) even₀ wide (h s) (sym s) x0⟩
  · show B 0 * (A 0)⁻¹ = M₀
    rw [A0, B0, inv_one, Matrix.mul_one]; rfl
  · have q := quotient (V := fun s => (lift (U s))ᵀ) unit hA hB s
    simp only [← nonsing_inv_eq_ringInverse] at q
    exact (Widths.entry q i j).congr_deriv (entries (P s) (U s) (S s) _ i j)

end Solution

/-- **The widths of a packet under any Hamilton function.** The second slopes `P`, `U` and `S` of the Hamilton function along the path are real and change continuously. The matrix of the widths starts at any symmetric
    `M₀` with positive imaginary part and obeys its equation for all times, before and after the start. It stays symmetric, and on each bounded stretch of time the packet is narrower than a fixed one. -/
theorem any_widths {ι : Type*} [Fintype ι] [DecidableEq ι] {P U S : ℝ → ι → ι → ℝ}
    (cP : ∀ i j, Continuous fun s => P s i j) (cU : ∀ i j, Continuous fun s => U s i j) (cS : ∀ i j, Continuous fun s => S s i j)
    (evenP : ∀ s i j, P s i j = P s j i) (evenS : ∀ s i j, S s i j = S s j i)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i)
    (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M : ℝ → ι → ι → ℂ, M 0 = M₀ ∧ (∀ s i j, M s i j = M s j i) ∧
      (∀ s i j, HasDerivAt (fun s => M s i j) (-(S s i j : ℂ) - ∑ k, (U s k i : ℂ) * M s k j - ∑ k, M s i k * U s k j - ∑ k, ∑ l, M s i k * P s k l * M s l j) s) ∧
      ∀ T, ∃ m, 0 < m ∧ ∀ s ∈ Set.Icc 0 T, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j := by
  obtain ⟨M, M0, sym, hM, pos⟩ := shape cP cU cS evenP evenS even₀ wide
  have cM : ∀ i j, Continuous fun s => M s i j := fun i j => continuous_iff_continuousAt.mpr fun s => (hM s i j).continuousAt
  exact ⟨M, M0, sym, hM, Widths.floor (fun i j => Complex.continuous_im.comp (cM i j)) pos⟩

#print axioms pair
#print axioms kept
#print axioms quotient
#print axioms smooth
#print axioms linear
#print axioms entries
#print axioms shape
#print axioms any_widths
end Anywidths
