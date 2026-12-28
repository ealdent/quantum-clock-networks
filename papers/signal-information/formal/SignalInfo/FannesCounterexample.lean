import SignalInfo.VonNeumann

/-!
# Four-State Obstruction to Extending Fannes–de Melo–Roga–Życzkowski (2012) Conjecture 1
and Exact 4-Cycle Gibbs-Manifold Optimum

Conjecture 1 of Fannes, de Melo, Roga, and Życzkowski (2012, arXiv:1104.2271, p. 10)
concerns **three** states (`n = 3`) and asks whether the von Neumann entropy of the
weighted entrywise root-fidelity matrix upper-bounds the Holevo information of any
three-state ensemble. That three-state conjecture is unaffected by the results here
(indeed, for three pure states, replacing a weighted Gram matrix by its entrywise
modulus preserves positive semidefiniteness and cannot decrease entropy).

We prove that the **four-state (`n = 4`) extension** fails even for strictly
positive-definite pure-state weighted Gram matrices whose entrywise modulus is also
strictly positive definite, and we compute the exact convex relaxation from the
graph-optimization theorem on the same 4-cycle:

For **every** `t ∈ (0, 1/2)`, let `A` be the signed 4-cycle adjacency matrix (three
edges `+1` and one frustrated edge `-1`), let `|A|` be the unsigned 4-cycle adjacency
matrix, and let `D₂` be the opposite-pair adjacency matrix (`(0,2)` and `(1,3)`).
Define:
- `H(t)   = (1/4)(I + t A)` (weighted Gram matrix of four equiprobable pure states in `ℂ⁴`),
- `|H(t)| = (1/4)(I + t |A|)` (its entrywise modulus / actual root-fidelity matrix),
- `G_*(t) = (1/4)(I + t |A| + t² D₂)` (the exact 4-cycle Gibbs-manifold maximizer).

We prove:
1. All three matrices `H(t)`, `|H(t)|`, `G_*(t)` are strictly positive-definite density
   matrices with diagonal `1/4` and 4-cycle edge magnitudes `t/4`.
2. `S(|H(t)|) < S(H(t)) < S(G_*(t))` strictly for every `0 < t < 1/2`, with explicit
   realization of `H(t)` by four equiprobable unit vectors in `ℂ⁴`.
3. `G_*(t)` attains the exact global maximum of `S(Γ)` over all complex `4 × 4` density
   matrices `Γ` with diagonal `1/4` and 4-cycle edge magnitudes `‖Γ i j‖ ≥ t/4`.
-/

noncomputable section
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator

namespace SignalInfo

/-- Signed 4-cycle adjacency matrix with edges `(0,1), (1,2), (2,3)` weight `+1`
and edge `(3,0)` weight `-1`. -/
def signedC4 : RMat (Fin 4) :=
  !![ 0,  1,  0, -1;
      1,  0,  1,  0;
      0,  1,  0,  1;
     -1,  0,  1,  0]

/-- Unsigned 4-cycle adjacency matrix `|signedC4|`. -/
def unsignedC4 : RMat (Fin 4) :=
  !![0, 1, 0, 1;
     1, 0, 1, 0;
     0, 1, 0, 1;
     1, 0, 1, 0]

/-- Opposite-vertex adjacency matrix on the 4-cycle (pairs `(0,2)` and `(1,3)`). -/
def oppC4 : RMat (Fin 4) :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Signed 4-state weighted Gram matrix `H(t) = (1/4)(I + t A)`. -/
def fannesH (t : ℝ) : RMat (Fin 4) :=
  (1 / 4 : ℝ) • ((1 : RMat (Fin 4)) + t • signedC4)

/-- Entrywise modulus matrix `|H(t)| = (1/4)(I + t |A|)`. -/
def fannesAbsH (t : ℝ) : RMat (Fin 4) :=
  (1 / 4 : ℝ) • ((1 : RMat (Fin 4)) + t • unsignedC4)

/-- Exact 4-cycle Gibbs-manifold maximizer `G_*(t) = (1/4)(I + t |A| + t² D₂)`. -/
def fannesGibbs (t : ℝ) : RMat (Fin 4) :=
  (1 / 4 : ℝ) • ((1 : RMat (Fin 4)) + t • unsignedC4 + (t ^ 2) • oppC4)

/-- Explicit orthogonal eigenvector matrix for `signedC4` (columns have eigenvalues
`+√2, +√2, -√2, -√2`). -/
def fannesU : RMat (Fin 4) :=
  let s : ℝ := Real.sqrt 2 / 2
  !![ 1 / 2,  1 / 2,  1 / 2,  1 / 2;
          s,      0,     -s,      0;
      1 / 2, -1 / 2,  1 / 2, -1 / 2;
          0,     -s,      0,      s]

/-- Explicit orthogonal eigenvector matrix for `unsignedC4` and `oppC4`
(columns have eigenvalues `+2, -2, 0, 0` for `unsignedC4` and `+1, +1, -1, -1` for `oppC4`). -/
def fannesV : RMat (Fin 4) :=
  let s : ℝ := Real.sqrt 2 / 2
  !![ 1 / 2,  1 / 2,  s,  0;
      1 / 2, -1 / 2,  0,  s;
      1 / 2,  1 / 2, -s,  0;
      1 / 2, -1 / 2,  0, -s]

private theorem sq_sqrt2_div_two : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem sqrt2_div_two_mul_self : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  rw [← sq]; exact sq_sqrt2_div_two

private theorem fannesU_orth_left : fannesUᴴ * fannesU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fannesU, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [sqrt2_div_two_mul_self]

private theorem fannesU_orth_right : fannesU * fannesUᴴ = 1 :=
  mul_eq_one_comm.mp fannesU_orth_left

private theorem fannesV_orth_left : fannesVᴴ * fannesV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fannesV, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [sqrt2_div_two_mul_self]

private theorem fannesV_orth_right : fannesV * fannesVᴴ = 1 :=
  mul_eq_one_comm.mp fannesV_orth_left

/-- Eigenvalues of `fannesH t`: `(1 + √2 t)/4` twice and `(1 - √2 t)/4` twice. -/
def fannesHEig (t : ℝ) : Fin 4 → ℝ :=
  ![(1 + Real.sqrt 2 * t) / 4, (1 + Real.sqrt 2 * t) / 4,
    (1 - Real.sqrt 2 * t) / 4, (1 - Real.sqrt 2 * t) / 4]

/-- Eigenvalues of `fannesAbsH t`: `(1 + 2t)/4`, `(1 - 2t)/4`, `1/4`, `1/4`. -/
def fannesAbsHEig (t : ℝ) : Fin 4 → ℝ :=
  ![(1 + 2 * t) / 4, (1 - 2 * t) / 4, 1 / 4, 1 / 4]

/-- Eigenvalues of `fannesGibbs t`: `(1+t)²/4`, `(1-t)²/4`, `(1-t²)/4`, `(1-t²)/4`. -/
def fannesGibbsEig (t : ℝ) : Fin 4 → ℝ :=
  ![(1 + t) ^ 2 / 4, (1 - t) ^ 2 / 4, (1 - t ^ 2) / 4, (1 - t ^ 2) / 4]

private theorem fannesH_diag (t : ℝ) :
    fannesH t = fannesU * diagonal (fannesHEig t) * fannesUᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    simp [fannesH, signedC4, fannesU, fannesHEig, Fin.sum_univ_four] <;>
    ring_nf <;>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    ring

private theorem fannesAbsH_diag (t : ℝ) :
    fannesAbsH t = fannesV * diagonal (fannesAbsHEig t) * fannesVᴴ := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    simp [fannesAbsH, unsignedC4, fannesV, fannesAbsHEig, Fin.sum_univ_four] <;>
    nlinarith [hs]

private theorem fannesGibbs_diag (t : ℝ) :
    fannesGibbs t = fannesV * diagonal (fannesGibbsEig t) * fannesVᴴ := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    simp [fannesGibbs, unsignedC4, oppC4, fannesV, fannesGibbsEig, Fin.sum_univ_four] <;>
    ring_nf <;>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    ring

private theorem unsignedC4_diag :
    unsignedC4 = fannesV * diagonal (![(2 : ℝ), -2, 0, 0]) * fannesVᴴ := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    simp [unsignedC4, fannesV, Fin.sum_univ_four] <;>
    nlinarith [hs]

private theorem toComplex_mul {n : Type*} [Fintype n] (A B : RMat n) :
    toComplex (A * B) = toComplex A * toComplex B := by
  ext i j
  simp [toComplex, Matrix.mul_apply]

private theorem toComplex_conjTranspose {n : Type*} (A : RMat n) :
    toComplex Aᴴ = (toComplex A)ᴴ := by
  ext i j
  simp [toComplex, conjTranspose_apply]

private theorem toComplex_one {n : Type*} [DecidableEq n] :
    toComplex (1 : RMat n) = (1 : CMat n) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toComplex]
  · simp [toComplex, h]

private theorem toComplex_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    toComplex (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [toComplex, h]

theorem fannesH_posDef {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    (fannesH t).PosDef := by
  have hsqrt2 : Real.sqrt 2 < 2 := by
    have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hpos : ∀ i : Fin 4, 0 < fannesHEig t i := by
    intro i; fin_cases i <;> simp [fannesHEig] <;> nlinarith [Real.sqrt_nonneg 2]
  have hH : (fannesH t).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fannesH, signedC4]
  refine ⟨hH, fun x hx => ?_⟩
  rw [fannesH_diag t]
  let y : Fin 4 → ℝ := fannesUᴴ.mulVec x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (fannesU * fannesUᴴ).mulVec x := by rw [fannesU_orth_right, one_mulVec]
      _ = fannesU.mulVec y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  have hquad : star x ⬝ᵥ (fannesU * diagonal (fannesHEig t) * fannesUᴴ).mulVec x =
      ∑ i : Fin 4, fannesHEig t i * (y i) ^ 2 := by
    have h1 : (fannesU * diagonal (fannesHEig t) * fannesUᴴ).mulVec x =
        fannesU.mulVec ((diagonal (fannesHEig t)).mulVec y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, dotProduct_mulVec]
    have h2 : star x ᵥ* fannesU = y := by
      ext i
      simp only [y, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, y i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy_ne (funext h)
  exact sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
    ⟨i₀, mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

theorem fannesAbsH_posDef {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    (fannesAbsH t).PosDef := by
  have hpos : ∀ i : Fin 4, 0 < fannesAbsHEig t i := by
    intro i; fin_cases i <;> simp [fannesAbsHEig] <;> linarith
  have hH : (fannesAbsH t).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fannesAbsH, unsignedC4]
  refine ⟨hH, fun x hx => ?_⟩
  rw [fannesAbsH_diag t]
  let y : Fin 4 → ℝ := fannesVᴴ.mulVec x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (fannesV * fannesVᴴ).mulVec x := by rw [fannesV_orth_right, one_mulVec]
      _ = fannesV.mulVec y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  have hquad : star x ⬝ᵥ (fannesV * diagonal (fannesAbsHEig t) * fannesVᴴ).mulVec x =
      ∑ i : Fin 4, fannesAbsHEig t i * (y i) ^ 2 := by
    have h1 : (fannesV * diagonal (fannesAbsHEig t) * fannesVᴴ).mulVec x =
        fannesV.mulVec ((diagonal (fannesAbsHEig t)).mulVec y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, dotProduct_mulVec]
    have h2 : star x ᵥ* fannesV = y := by
      ext i
      simp only [y, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, y i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy_ne (funext h)
  exact sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
    ⟨i₀, mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

theorem fannesGibbs_posDef {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (fannesGibbs t).PosDef := by
  have hpos : ∀ i : Fin 4, 0 < fannesGibbsEig t i := by
    intro i; fin_cases i <;> simp [fannesGibbsEig, abs_of_pos ht0] <;> nlinarith
  have hH : (fannesGibbs t).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fannesGibbs, unsignedC4, oppC4]
  refine ⟨hH, fun x hx => ?_⟩
  rw [fannesGibbs_diag t]
  let y : Fin 4 → ℝ := fannesVᴴ.mulVec x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (fannesV * fannesVᴴ).mulVec x := by rw [fannesV_orth_right, one_mulVec]
      _ = fannesV.mulVec y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  have hquad : star x ⬝ᵥ (fannesV * diagonal (fannesGibbsEig t) * fannesVᴴ).mulVec x =
      ∑ i : Fin 4, fannesGibbsEig t i * (y i) ^ 2 := by
    have h1 : (fannesV * diagonal (fannesGibbsEig t) * fannesVᴴ).mulVec x =
        fannesV.mulVec ((diagonal (fannesGibbsEig t)).mulVec y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, dotProduct_mulVec]
    have h2 : star x ᵥ* fannesV = y := by
      ext i
      simp only [y, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, y i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy_ne (funext h)
  exact sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
    ⟨i₀, mem_univ i₀, mul_pos (hpos i₀) (sq_pos_of_ne_zero hi₀)⟩

theorem fannesH_trace (t : ℝ) : (fannesH t).trace = 1 := by
  simp [fannesH, signedC4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  norm_num

theorem fannesAbsH_trace (t : ℝ) : (fannesAbsH t).trace = 1 := by
  simp [fannesAbsH, unsignedC4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  norm_num

theorem fannesGibbs_trace (t : ℝ) : (fannesGibbs t).trace = 1 := by
  simp [fannesGibbs, unsignedC4, oppC4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  norm_num

theorem fannes_abs_eq {t : ℝ} (ht0 : 0 ≤ t) (i j : Fin 4) :
    |fannesH t i j| = fannesAbsH t i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fannesH, fannesAbsH, signedC4, unsignedC4, abs_mul, abs_of_nonneg ht0]

/-- Even power series for `g(x) = (1+x) log(1+x) + (1-x) log(1-x)` on `|x| < 1`. -/
private theorem g_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ => x ^ (2 * m + 2) / (((m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)))
      ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) hx
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa [abs_neg] using hx)
  have hcomb := (h1.add h2).neg.add ((h1.sub h2).mul_left x)
  have hval : -(-Real.log (1 - x) + -Real.log (1 - -x)) +
      x * (-Real.log (1 - x) - -Real.log (1 - -x)) =
      (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) := by
    simp only [sub_neg_eq_add]; ring
  rw [hval] at hcomb
  let a : ℕ → ℝ := fun j =>
    -(x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) + (-x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) +
    x * (x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) - (-x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
  have hpair : ∀ m : ℕ,
      a (2 * m) + a (2 * m + 1) =
      x ^ (2 * m + 2) / (((m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) := by
    intro m
    have hodd : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
      rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
    have heven : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
      rw [neg_pow, Even.neg_one_pow ⟨m + 1, by omega⟩]; ring
    dsimp only [a]
    rw [hodd, show 2 * m + 1 + 1 = 2 * m + 2 by omega, heven]
    have hne1 : (((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne2 : (((2 * m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne3 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hpow : x * x ^ (2 * m + 1) = x ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
    field_simp [hne1, hne2, hne3]
    push_cast
    linear_combination (2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 2) * hpow -
      (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * hpow
  have hcomb' : HasSum a ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) := by
    refine hcomb.congr_fun fun j => ?_
    dsimp only [a]; push_cast; ring
  have hpartial : ∀ N : ℕ,
      ∑ m ∈ range N, x ^ (2 * m + 2) / (((m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) =
      ∑ j ∈ range (2 * N), a j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        sum_range_succ, sum_range_succ, add_assoc, hpair N]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
    have hnn : 0 ≤ x ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; positivity
    positivity)]
  simp_rw [hpartial]
  have hsub_tend : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  exact hcomb'.tendsto_sum_nat.comp hsub_tend

/-- Strict scalar inequality: for `g(x) = (1+x) log(1+x) + (1-x) log(1-x)` and every
`t ∈ (0, 1/2)`, `2 g(√2 t) < g(2 t)`. -/
private theorem fannes_scalar_gap {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)
    2 * g (Real.sqrt 2 * t) < g (2 * t) := by
  intro g
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hS1 := (g_hasSum (x := Real.sqrt 2 * t) (by
    rw [abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht0)]; nlinarith)).mul_left 2
  have hS2 := g_hasSum (x := 2 * t) (by rw [abs_of_pos (by linarith)]; linarith)
  have hcoef : ∀ k : ℕ, (2 : ℝ) * 2 ^ (k + 1) ≤ 4 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (2 : ℝ) (k + 1), pow_succ (4 : ℝ) (k + 1)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 1)]
  have hpow_le : ∀ m : ℕ, 2 * (Real.sqrt 2 * t) ^ (2 * m + 2) ≤ (2 * t) ^ (2 * m + 2) := by
    intro m
    rw [mul_pow, mul_pow]
    have h2m : (Real.sqrt 2) ^ (2 * m + 2) = 2 ^ (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, Real.sq_sqrt (by norm_num)]
    have h4m : (2 : ℝ) ^ (2 * m + 2) = 4 ^ (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [h2m, h4m]
    nlinarith [hcoef m, pow_nonneg ht0.le (2 * m + 2)]
  refine hasSum_lt (i := 1) (fun m => ?_) ?_ hS1 hS2
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hpow_le m) (by positivity)
  · rw [← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have h1 : (Real.sqrt 2 * t) ^ 4 = 4 * t ^ 4 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; ring
    have h2 : (2 * t) ^ 4 = 16 * t ^ 4 := by ring
    rw [show 2 * 1 + 2 = 4 by rfl, h1, h2]
    have ht4 : 0 < t ^ 4 := pow_pos ht0 4
    linarith

/-- Strict scalar inequality `4 g(t) < 2 g(√2 t)` for every `t ∈ (0, 1/2)`.
The `m = 0` terms match (`4 t² = 4 t²`), every `m ≥ 1` term satisfies `4 t^(2m+2) ≤ 2 (√2 t)^(2m+2)`,
and `m = 1` is strict (`4 t⁴ < 8 t⁴`). -/
private theorem fannes_gibbs_scalar_gap {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)
    4 * g t < 2 * g (Real.sqrt 2 * t) := by
  intro g
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hS1 := (g_hasSum (x := t) (by rw [abs_of_pos ht0]; linarith)).mul_left 4
  have hS2 := (g_hasSum (x := Real.sqrt 2 * t) (by
    rw [abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht0)]; nlinarith)).mul_left 2
  have hcoef : ∀ k : ℕ, (4 : ℝ) ≤ 2 * 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (2 : ℝ) (k + 1)]
      nlinarith
  have hpow_le : ∀ m : ℕ, 4 * t ^ (2 * m + 2) ≤ 2 * (Real.sqrt 2 * t) ^ (2 * m + 2) := by
    intro m
    rw [mul_pow]
    have h2m : (Real.sqrt 2) ^ (2 * m + 2) = 2 ^ (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h2m]
    nlinarith [hcoef m, pow_nonneg ht0.le (2 * m + 2)]
  refine hasSum_lt (i := 1) (fun m => ?_) ?_ hS1 hS2
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hpow_le m) (by positivity)
  · rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have h1 : (Real.sqrt 2 * t) ^ 4 = 4 * t ^ 4 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; ring
    rw [show 2 * 1 + 2 = 4 by rfl, h1]
    have ht4 : 0 < t ^ 4 := pow_pos ht0 4
    linarith

/-- **Four-State Obstruction to Extending Fannes–de Melo–Roga–Życzkowski (2012) Conjecture 1**:
For every `t ∈ (0, 1/2)`, the 4-state positive-definite weighted Gram matrix `H(t)` has
strictly greater von Neumann entropy than its positive-definite entrywise modulus `|H(t)|`,
and is realized by 4 explicit equiprobable unit vectors in `ℂ⁴` whose average state `ρ̄(t)`
satisfies `S(|H(t)|) < S(ρ̄(t)) = S(H(t))`. (Fannes et al.'s three-state Conjecture 1 is unaffected.) -/
theorem fannes_four_state_counterexample {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let hH := (toComplex_posSemidef (fannesH_posDef ht0 ht1).posSemidef).isHermitian
    let hAbs := (toComplex_posSemidef (fannesAbsH_posDef ht0 ht1).posSemidef).isHermitian
    vNEntropy hAbs < vNEntropy hH ∧
    ∃ (ψ : Fin 4 → Fin 4 → ℂ),
      (∀ i, ∑ k, ‖ψ i k‖ ^ 2 = 1) ∧
      (∀ i j, ‖∑ k, star (ψ i k) * ψ j k‖ = 4 * fannesAbsH t i j) ∧
      (∃ (hρ : (∑ i : Fin 4, (1 / 4 : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))).IsHermitian),
        vNEntropy hAbs < vNEntropy hρ ∧ vNEntropy hρ = vNEntropy hH) := by
  intro hH hAbs
  have hUH : toComplex (fannesH t) =
      toComplex fannesU * diagonal (fun i => (fannesHEig t i : ℂ)) * (toComplex fannesU)ᴴ := by
    rw [← toComplex_conjTranspose, ← toComplex_diagonal, ← toComplex_mul, ← toComplex_mul,
      ← fannesH_diag t]
  have hU_l : (toComplex fannesU)ᴴ * toComplex fannesU = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesU_orth_left, toComplex_one]
  have hU_r : toComplex fannesU * (toComplex fannesU)ᴴ = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesU_orth_right, toComplex_one]
  have hVM : toComplex (fannesAbsH t) =
      toComplex fannesV * diagonal (fun i => (fannesAbsHEig t i : ℂ)) * (toComplex fannesV)ᴴ := by
    rw [← toComplex_conjTranspose, ← toComplex_diagonal, ← toComplex_mul, ← toComplex_mul,
      ← fannesAbsH_diag t]
  have hV_l : (toComplex fannesV)ᴴ * toComplex fannesV = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesV_orth_left, toComplex_one]
  have hV_r : toComplex fannesV * (toComplex fannesV)ᴴ = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesV_orth_right, toComplex_one]
  have hSH : vNEntropy hH = -(∑ i : Fin 4, fannesHEig t i * Real.log (fannesHEig t i)) :=
    vNEntropy_eq_of_unitary_diag hH (toComplex fannesU) hU_l hU_r (fannesHEig t) hUH
  have hSAbs : vNEntropy hAbs = -(∑ i : Fin 4, fannesAbsHEig t i * Real.log (fannesAbsHEig t i)) :=
    vNEntropy_eq_of_unitary_diag hAbs (toComplex fannesV) hV_l hV_r (fannesAbsHEig t) hVM
  have hgap : vNEntropy hAbs < vNEntropy hH := by
    rw [hSH, hSAbs]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
    have hp1 : 0 < 1 + Real.sqrt 2 * t := by nlinarith [Real.sqrt_nonneg 2]
    have hm1 : 0 < 1 - Real.sqrt 2 * t := by nlinarith [Real.sqrt_nonneg 2]
    have hp2 : 0 < 1 + 2 * t := by linarith
    have hm2 : 0 < 1 - 2 * t := by linarith
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    simp [Fin.sum_univ_four, fannesHEig, fannesAbsHEig]
    rw [Real.log_div hp1.ne' h4, Real.log_div hm1.ne' h4,
        Real.log_div hp2.ne' h4, Real.log_div hm2.ne' h4]
    have hsc := fannes_scalar_gap ht0 ht1
    dsimp only at hsc
    linarith
  refine ⟨hgap, ?_⟩
  let R : CMat (Fin 4) :=
    diagonal (fun k => ((Real.sqrt (fannesHEig t k) : ℝ) : ℂ)) * (toComplex fannesU)ᴴ
  have hRtR : Rᴴ * R = toComplex (fannesH t) := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
    have hnn : ∀ k : Fin 4, 0 ≤ fannesHEig t k := fun k => by
      fin_cases k <;> simp [fannesHEig] <;> nlinarith [Real.sqrt_nonneg 2]
    rw [hUH]
    simp only [R, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc]
    congr 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext k
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hnn k)]
  let ψ : Fin 4 → Fin 4 → ℂ := fun i k => 2 * R k i
  have hgram : ∀ i j, ∑ k : Fin 4, star (ψ i k) * ψ j k = 4 * toComplex (fannesH t) i j := by
    intro i j
    have hij := congrFun (congrFun hRtR i) j
    simp only [Matrix.mul_apply, conjTranspose_apply] at hij
    have h1 : ∀ k : Fin 4, star (ψ i k) * ψ j k = 4 * (star (R k i) * R k j) := fun k => by
      simp only [ψ, star_mul', star_ofNat]; ring
    simp_rw [h1, ← mul_sum, hij]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro i
    have h := congrArg Complex.re (hgram i i)
    have hdiag : fannesH t i i = 1 / 4 := by
      fin_cases i <;> simp [fannesH, signedC4]
    have hre : (∑ k : Fin 4, star (ψ i k) * ψ i k).re = ∑ k : Fin 4, ‖ψ i k‖ ^ 2 := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, toComplex, Matrix.map_apply, hdiag] at h
    simpa using h
  · intro i j
    rw [hgram i j, norm_mul, toComplex, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
      fannes_abs_eq ht0.le i j]
    norm_num
  · have hρ_eq : (∑ i : Fin 4, (1 / 4 : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))) =
        R * Rᴴ := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.mul_apply,
        conjTranspose_apply, ψ]
      refine sum_congr rfl fun i _ => ?_
      simp only [star_mul', star_ofNat]; ring
    refine ⟨hρ_eq ▸ (posSemidef_mul_conjTranspose_self' R).isHermitian, ?_⟩
    have hent : vNEntropy (hρ_eq ▸ (posSemidef_mul_conjTranspose_self' R).isHermitian) =
        vNEntropy hH := by
      have hcongr : ∀ {A B : CMat (Fin 4)} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
          vNEntropy hA = vNEntropy hB := fun hAB _ _ => by subst hAB; rfl
      calc
        vNEntropy (hρ_eq ▸ (posSemidef_mul_conjTranspose_self' R).isHermitian)
          = vNEntropy (posSemidef_mul_conjTranspose_self' R).isHermitian :=
            hcongr hρ_eq _ _
        _ = vNEntropy (posSemidef_conjTranspose_mul_self R).isHermitian :=
            vNEntropy_mul_conjTranspose_eq R
        _ = vNEntropy hH := hcongr hRtR _ _
    exact ⟨hgap.trans_eq hent.symm, hent⟩

/-- Trace of `exp (β • unsignedC4)` is `exp(2β) + exp(-2β) + 2`. -/
private theorem trace_exp_unsignedC4 (β : ℝ) :
    (NormedSpace.exp ℝ (β • unsignedC4)).trace = Real.exp (2 * β) + Real.exp (-(2 * β)) + 2 := by
  let K : RMat (Fin 4) := β • unsignedC4
  let d : Fin 4 → ℝ := ![2 * β, -(2 * β), 0, 0]
  have hKdiag : K = fannesV * diagonal d * fannesVᴴ := by
    have h1 : K = β • (fannesV * diagonal (![(2 : ℝ), -2, 0, 0]) * fannesVᴴ) := by
      simp only [K, ← unsignedC4_diag]
    rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; fin_cases i <;> simp [d] <;> ring
    · simp [h]
  have hpow : ∀ m : ℕ, K ^ m = fannesV * diagonal (fun k => (d k) ^ m) * fannesVᴴ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      have h1 : diagonal (fun _ : Fin 4 => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [h1, Matrix.mul_one, fannesV_orth_right]
    | succ m ih =>
      rw [pow_succ, ih, hKdiag]
      calc (fannesV * diagonal (fun k => (d k) ^ m) * fannesVᴴ) * (fannesV * diagonal d * fannesVᴴ)
          = fannesV * (diagonal (fun k => (d k) ^ m) * (fannesVᴴ * fannesV) * diagonal d) * fannesVᴴ := by
              simp only [Matrix.mul_assoc]
        _ = fannesV * diagonal (fun k => (d k) ^ (m + 1)) * fannesVᴴ := by
              rw [fannesV_orth_left, Matrix.mul_one, diagonal_mul_diagonal]
              simp_rw [← pow_succ]
  have hhas : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • K ^ m).trace)
      (NormedSpace.exp ℝ K).trace := by
    have hc : Continuous (Matrix.trace : RMat (Fin 4) → ℝ) := by
      change Continuous (fun A : RMat (Fin 4) => ∑ i : Fin 4, A i i)
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    let trHom : RMat (Fin 4) →+ ℝ :=
      { toFun := Matrix.trace, map_zero' := trace_zero (Fin 4) ℝ, map_add' := trace_add }
    exact (NormedSpace.exp_series_hasSum_exp' K (𝕂 := ℝ)).map trHom hc
  have hterm : ∀ m : ℕ, ((m.factorial : ℝ)⁻¹ • K ^ m).trace =
      ∑ k : Fin 4, (m.factorial : ℝ)⁻¹ * (d k) ^ m := fun m => by
    rw [trace_smul, hpow m, trace_mul_cycle, fannesV_orth_left, Matrix.one_mul, trace_diagonal,
      smul_eq_mul, mul_sum]
  simp_rw [hterm] at hhas
  have hhas2 : HasSum (fun m : ℕ => ∑ k : Fin 4, (m.factorial : ℝ)⁻¹ * (d k) ^ m)
      (∑ k : Fin 4, Real.exp (d k)) := by
    refine hasSum_sum fun k _ => ?_
    have h1 := NormedSpace.exp_series_hasSum_exp' (d k) (𝕂 := ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h1
    simpa [smul_eq_mul] using h1
  rw [hhas.unique hhas2]
  simp [Fin.sum_univ_four, d, Real.exp_zero]
  ring

/-- Exact closed-form entropy of the 4-cycle Gibbs maximizer `G_*(t)`:
`S(G_*(t)) = log 4 - (1+t) log(1+t) - (1-t) log(1-t)`. -/
theorem fannesGibbs_entropy {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let hG := (toComplex_posSemidef (fannesGibbs_posDef ht0 ht1).posSemidef).isHermitian
    vNEntropy hG = Real.log 4 - ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) := by
  intro hG
  have hVG : toComplex (fannesGibbs t) =
      toComplex fannesV * diagonal (fun i => (fannesGibbsEig t i : ℂ)) * (toComplex fannesV)ᴴ := by
    rw [← toComplex_conjTranspose, ← toComplex_diagonal, ← toComplex_mul, ← toComplex_mul,
      ← fannesGibbs_diag t]
  have hV_l : (toComplex fannesV)ᴴ * toComplex fannesV = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesV_orth_left, toComplex_one]
  have hV_r : toComplex fannesV * (toComplex fannesV)ᴴ = 1 := by
    rw [← toComplex_conjTranspose, ← toComplex_mul, fannesV_orth_right, toComplex_one]
  rw [vNEntropy_eq_of_unitary_diag hG (toComplex fannesV) hV_l hV_r (fannesGibbsEig t) hVG]
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have h1mt2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  simp [Fin.sum_univ_four, fannesGibbsEig]
  rw [Real.log_div (pow_ne_zero 2 hp.ne') h4,
      Real.log_div (pow_ne_zero 2 hm.ne') h4,
      Real.log_div (by nlinarith : (1 - t ^ 2) ≠ 0) h4,
      Real.log_pow, Real.log_pow, h1mt2, Real.log_mul hp.ne' hm.ne']
  push_cast
  ring

/-- **Exact 4-Cycle Gibbs-Manifold Optimum and Strict Ordering `S(|H(t)|) < S(H(t)) < S(G_*(t))`**:
For every `t ∈ (0, 1/2)`:
1. `S(|H(t)|) < S(H(t)) < S(G_*(t))` strictly;
2. `G_*(t)` attains the exact global maximum of von Neumann entropy over ALL complex `4 × 4`
   density matrices `Γ` with diagonal `1/4` and 4-cycle edge magnitudes `‖Γ i j‖ ≥ (t/4) |A|_{ij}`. -/
theorem fannes_four_cycle_gibbs_optimum {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let hAbs := (toComplex_posSemidef (fannesAbsH_posDef ht0 ht1).posSemidef).isHermitian
    let hH := (toComplex_posSemidef (fannesH_posDef ht0 ht1).posSemidef).isHermitian
    let hG := (toComplex_posSemidef (fannesGibbs_posDef ht0 (by linarith)).posSemidef).isHermitian
    vNEntropy hAbs < vNEntropy hH ∧
    vNEntropy hH < vNEntropy hG ∧
    (∀ {Γ : CMat (Fin 4)} (hΓ_psd : Γ.PosSemidef),
      (∀ i, Γ i i = (1 / 4 : ℂ)) →
      (∀ i j, i ≠ j → (t / 4) * unsignedC4 i j ≤ ‖Γ i j‖) →
      vNEntropy hΓ_psd.isHermitian ≤ vNEntropy hG) := by
  intro hAbs hH hG
  have hlt1 : vNEntropy hAbs < vNEntropy hH := (fannes_four_state_counterexample ht0 ht1).1
  have hSG : vNEntropy hG =
      Real.log 4 - ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) :=
    fannesGibbs_entropy ht0 (by linarith)
  have hlt2 : vNEntropy hH < vNEntropy hG := by
    have hUH : toComplex (fannesH t) =
        toComplex fannesU * diagonal (fun i => (fannesHEig t i : ℂ)) * (toComplex fannesU)ᴴ := by
      rw [← toComplex_conjTranspose, ← toComplex_diagonal, ← toComplex_mul, ← toComplex_mul,
        ← fannesH_diag t]
    have hU_l : (toComplex fannesU)ᴴ * toComplex fannesU = 1 := by
      rw [← toComplex_conjTranspose, ← toComplex_mul, fannesU_orth_left, toComplex_one]
    have hU_r : toComplex fannesU * (toComplex fannesU)ᴴ = 1 := by
      rw [← toComplex_conjTranspose, ← toComplex_mul, fannesU_orth_right, toComplex_one]
    have hSH : vNEntropy hH = -(∑ i : Fin 4, fannesHEig t i * Real.log (fannesHEig t i)) :=
      vNEntropy_eq_of_unitary_diag hH (toComplex fannesU) hU_l hU_r (fannesHEig t) hUH
    rw [hSH, hSG]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
    have hp1 : 0 < 1 + Real.sqrt 2 * t := by nlinarith [Real.sqrt_nonneg 2]
    have hm1 : 0 < 1 - Real.sqrt 2 * t := by nlinarith [Real.sqrt_nonneg 2]
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    simp [Fin.sum_univ_four, fannesHEig]
    rw [Real.log_div hp1.ne' h4, Real.log_div hm1.ne' h4]
    have hsc := fannes_gibbs_scalar_gap ht0 ht1
    dsimp only at hsc
    linarith
  refine ⟨hlt1, hlt2, ?_⟩
  intro Γ hΓ_psd hΓ_diag hΓ_off
  have hΓ_tr : Γ.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, hΓ_diag]
    norm_num
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  let β : ℝ := (1 / 2) * Real.log ((1 + t) / (1 - t))
  have hβ_nn : 0 ≤ β := by
    have hgt : 1 ≤ (1 + t) / (1 - t) := (one_le_div hm).mpr (by linarith)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hgt)
  let K : RMat (Fin 4) := β • unsignedC4
  have hK_sym : K.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, unsignedC4]
  have hK_off : ∀ i j : Fin 4, i ≠ j → 0 ≤ K i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [K, unsignedC4, hβ_nn] at hij ⊢
  have hcert := dual_certificate hΓ_psd hΓ_tr K hK_sym hK_off
    (fun i j => (t / 4) * unsignedC4 i j) hΓ_off
  have htr_exp : (NormedSpace.exp ℝ K).trace = 4 / (1 - t ^ 2) := by
    rw [trace_exp_unsignedC4 β]
    have h2β : 2 * β = Real.log ((1 + t) / (1 - t)) := by dsimp [β]; ring
    rw [h2β, Real.exp_neg, Real.exp_log (div_pos hp hm), inv_div]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hp.ne', hm.ne', hne]
    ring
  have hdiag_sum : ∑ i : Fin 4, (Γ i i).re * K i i = 0 := by
    simp [Fin.sum_univ_four, K, unsignedC4]
  have hoff_sum : ∑ i : Fin 4, ∑ j : Fin 4,
      (if i ≠ j then K i j * ((t / 4) * unsignedC4 i j) else 0) = 2 * β * t := by
    simp [Fin.sum_univ_four, K, unsignedC4]; ring
  rw [htr_exp, hdiag_sum, hoff_sum] at hcert
  rw [hSG]
  have h1mt2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  have hlog_tr : Real.log (4 / (1 - t ^ 2)) = Real.log 4 - (Real.log (1 + t) + Real.log (1 - t)) := by
    rw [Real.log_div (by norm_num) (by nlinarith : (1 - t ^ 2) ≠ 0), h1mt2,
      Real.log_mul hp.ne' hm.ne']
  have h2βt : 2 * β * t = t * (Real.log (1 + t) - Real.log (1 - t)) := by
    dsimp [β]; rw [Real.log_div hp.ne' hm.ne']; ring
  rw [hlog_tr, h2βt] at hcert
  linarith

end SignalInfo
