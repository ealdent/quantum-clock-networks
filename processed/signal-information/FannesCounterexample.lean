import VonNeumann

/-!
# Refutation of Fannes–de Melo–Roga–Życzkowski (2012) Conjecture 1 for Four States

Fannes, de Melo, Roga, and Życzkowski (arXiv:1104.2271, Conjecture 1) asked whether the
von Neumann entropy of the weighted entrywise root-fidelity matrix upper-bounds the Holevo
information of an ensemble (equivalently, for pure states, whether replacing each entry of a
positive-definite weighted Gram matrix `H` by its modulus `|H|` cannot decrease entropy).

We prove that for **every** `t ∈ (0, 1/2)`, the 4-state equiprobable real pure-state ensemble
with weighted Gram matrix `H(t) = (1/4)(I + t A)` (where `A` is the signed 4-cycle adjacency
matrix with one negative edge) and entrywise modulus `|H(t)| = (1/4)(I + t |A|)` satisfies:
1. Both `H(t)` and `|H(t)|` are strictly positive-definite density matrices with identical
   diagonal `1/4` and identical entrywise moduli `‖H(t)_{ij}‖ = |H(t)|_{ij}`.
2. There exist 4 explicit unit vectors `ψ₀, ψ₁, ψ₂, ψ₃ ∈ ℂ⁴` whose uniform average state
   `ρ̄(t) = (1/4) ∑ |ψᵢ⟩⟨ψᵢ|` has pairwise root fidelities `|⟨ψᵢ|ψⱼ⟩| = 4 |H(t)|_{ij}` and
   exact Holevo information `S(ρ̄(t)) = S(H(t))`.
3. `S(|H(t)|) < S(H(t))` strictly for every `0 < t < 1/2`.
-/

noncomputable section
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder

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

/-- Signed 4-state weighted Gram matrix `H(t) = (1/4)(I + t A)`. -/
def fannesH (t : ℝ) : RMat (Fin 4) :=
  (1 / 4 : ℝ) • ((1 : RMat (Fin 4)) + t • signedC4)

/-- Entrywise modulus matrix `|H(t)| = (1/4)(I + t |A|)`. -/
def fannesAbsH (t : ℝ) : RMat (Fin 4) :=
  (1 / 4 : ℝ) • ((1 : RMat (Fin 4)) + t • unsignedC4)

/-- Explicit orthogonal eigenvector matrix for `signedC4` (columns have eigenvalues
`+√2, +√2, -√2, -√2`). -/
def fannesU : RMat (Fin 4) :=
  let s : ℝ := Real.sqrt 2 / 2
  !![ 1 / 2,  1 / 2,  1 / 2,  1 / 2;
          s,      0,     -s,      0;
      1 / 2, -1 / 2,  1 / 2, -1 / 2;
          0,     -s,      0,      s]

/-- Explicit orthogonal eigenvector matrix for `unsignedC4` (columns have eigenvalues
`+2, -2, 0, 0`). -/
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

theorem fannesH_trace (t : ℝ) : (fannesH t).trace = 1 := by
  simp [fannesH, signedC4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  norm_num

theorem fannesAbsH_trace (t : ℝ) : (fannesAbsH t).trace = 1 := by
  simp [fannesAbsH, unsignedC4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  norm_num

theorem fannes_abs_eq {t : ℝ} (ht0 : 0 ≤ t) (i j : Fin 4) :
    |fannesH t i j| = fannesAbsH t i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fannesH, fannesAbsH, signedC4, unsignedC4, abs_mul, abs_of_nonneg ht0]

/-- Strict scalar inequality: for `g(x) = (1+x) log(1+x) + (1-x) log(1-x)` and every
`t ∈ (0, 1/2)`, `2 g(√2 t) < g(2 t)`. Proved via the exact even power series
`g(x) = ∑_{m=0}^∞ x^(2m+2) / ((m+1)(2m+1))`: the `m = 0` terms cancel (`4t² = 2·2t²`),
every `m ≥ 1` term satisfies `2(√2 t)^(2m+2) ≤ (2t)^(2m+2)`, and `m = 1` is strict (`8t⁴ < 16t⁴`). -/
private theorem fannes_scalar_gap {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)
    2 * g (Real.sqrt 2 * t) < g (2 * t) := by
  intro g
  have hg_sum : ∀ x : ℝ, |x| < 1 →
      HasSum (fun m : ℕ => x ^ (2 * m + 2) / (((m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))) (g x) := by
    intro x hx
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) hx
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa [abs_neg] using hx)
    have hcomb := (h1.add h2).neg.add ((h1.sub h2).mul_left x)
    have hval : -(-Real.log (1 - x) + -Real.log (1 - -x)) +
        x * (-Real.log (1 - x) - -Real.log (1 - -x)) = g x := by
      simp only [sub_neg_eq_add, g]; ring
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
    have hcomb' : HasSum a (g x) := by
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
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hS1 := (hg_sum (Real.sqrt 2 * t) (by
    rw [abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht0)]; nlinarith)).mul_left 2
  have hS2 := hg_sum (2 * t) (by rw [abs_of_pos (by linarith)]; linarith)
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

/-- **Refutation of Fannes–de Melo–Roga–Życzkowski (2012) Conjecture 1 for all `0 < t < 1/2`**:
The 4-state positive-definite weighted Gram matrix `H(t)` has strictly greater von Neumann
entropy than its entrywise modulus `|H(t)|`, and is realized by 4 explicit equiprobable unit
vectors in `ℂ⁴` whose average state `ρ̄(t)` satisfies `S(|H(t)|) < S(ρ̄(t))`. -/
theorem fannes_conjecture1_counterexample {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let hH := (toComplex_posSemidef (fannesH_posDef ht0 ht1).posSemidef).isHermitian
    let hAbs := (toComplex_posSemidef (fannesAbsH_posDef ht0 ht1).posSemidef).isHermitian
    vNEntropy hAbs < vNEntropy hH ∧
    ∃ (ψ : Fin 4 → Fin 4 → ℂ),
      (∀ i, ∑ k, ‖ψ i k‖ ^ 2 = 1) ∧
      (∀ i j, ‖∑ k, star (ψ i k) * ψ j k‖ = 4 * fannesAbsH t i j) ∧
      (∃ (hρ : (∑ i : Fin 4, (1 / 4 : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))).IsHermitian),
        vNEntropy hAbs < vNEntropy hρ) := by
  intro hH hAbs
  -- Compute exact entropies of H(t) and |H(t)| via unitary diagonalization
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
  -- Express S(H(t)) - S(|H(t)|) = (g(2t) - 2 g(√2 t)) / 4 > 0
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
  -- Construct explicit 4 pure states from R = diag(√(fannesHEig t)) * fannesUᴴ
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
  -- Unit vectors ψ i k = 2 * R k i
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
  · -- Average state ρ̄ = (1/4) ∑ |ψᵢ⟩⟨ψᵢ| = R * Rᴴ
    have hρ_eq : (∑ i : Fin 4, (1 / 4 : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))) =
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
    rw [hent]
    exact hgap

end SignalInfo
