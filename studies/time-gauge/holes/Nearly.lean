import Ownclock
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- **How sure is the own time of a pair?** A pair of parts has a state, written as a matrix `C`: the entry `C r h` belongs to the state `r` of the first part and the state `h` of the second one. The state brings its own movement along, with the energy minus the logarithm of the weights. The weights of a real state are never known exactly. This page shows that this does not matter much. If the weights are close to known ones, the own movement does almost the same to the state as the movement by the known weights. The error has an exact bound that can be computed from the state. -/
namespace Nearly
open scoped ComplexConjugate Matrix ComplexOrder
open Ownclock

variable {ρ η : Type*} [Fintype ρ] [Fintype η] [DecidableEq ρ]

/-- `V` and `p` are the states of sharp weight and the weights of `A`. -/
structure Weighs (A V : Matrix ρ ρ ℂ) (p : ρ → ℝ) : Prop where
  left : V * Vᴴ = 1
  right : Vᴴ * V = 1
  is : A = V * Matrix.diagonal (fun k => (p k : ℂ)) * Vᴴ
  pos : ∀ k, 0 ≤ p k

/-- Every state of a pair has weights. `C * Cᴴ` is what the first part looks like alone. -/
theorem weighs (C : Matrix ρ η ℂ) : ∃ V p, Weighs (C * Cᴴ) V p := by
  have h := Matrix.posSemidef_self_mul_conjTranspose C
  refine ⟨h.isHermitian.eigenvectorUnitary, h.isHermitian.eigenvalues, ?_, ?_, ?_, fun k => h.eigenvalues_nonneg k⟩
  · exact (Matrix.mem_unitaryGroup_iff).mp h.isHermitian.eigenvectorUnitary.2
  · exact (Matrix.mem_unitaryGroup_iff').mp h.isHermitian.eigenvectorUnitary.2
  · exact h.isHermitian.spectral_theorem

/-- The own movement of the first part: the state with the weight `p` gets the energy `-log p`. -/
noncomputable def own (V : Matrix ρ ρ ℂ) (p : ρ → ℝ) (t : ℝ) : Matrix ρ ρ ℂ := V * Matrix.diagonal (fun k => phase (p k) t) * Vᴴ

/-- The movement by given weights `σ` in the given states. -/
noncomputable def given (σ : ρ → ℝ) (t : ℝ) : Matrix ρ ρ ℂ := Matrix.diagonal fun r => phase (σ r) t

/-- The length of a state. -/
noncomputable def size (A : Matrix ρ η ℂ) : ℝ := ‖(WithLp.toLp 2 fun x : ρ × η => A x.1 x.2 : EuclideanSpace ℂ (ρ × η))‖

omit [DecidableEq ρ] in
theorem size_sq (A : Matrix ρ η ℂ) : size A ^ 2 = ∑ r, ∑ h, ‖A r h‖ ^ 2 := by
  rw [size, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

omit [DecidableEq ρ] in
theorem size_nonneg (A : Matrix ρ η ℂ) : 0 ≤ size A := norm_nonneg _

omit [DecidableEq ρ] in
theorem size_le (A B D : Matrix ρ η ℂ) : size (A - D) ≤ size (A - B) + size (B - D) := by
  have e : (WithLp.toLp 2 fun x : ρ × η => (A - D) x.1 x.2 : EuclideanSpace ℂ (ρ × η)) = (WithLp.toLp 2 fun x : ρ × η => (A - B) x.1 x.2) + (WithLp.toLp 2 fun x : ρ × η => (B - D) x.1 x.2) := by
    ext x
    simp
  rw [size, e]
  exact norm_add_le _ _

/-- Two phases differ by at most the difference of the logarithms times the time. -/
theorem apart (p q t : ℝ) : ‖phase p t - phase q t‖ ^ 2 ≤ t ^ 2 * (Real.log p - Real.log q) ^ 2 := by
  have e : ‖phase p t - phase q t‖ ^ 2 = 2 - 2 * Real.cos (t * Real.log p - t * Real.log q) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, phase_norm, phase_norm]
    have : phase p t * conj (phase q t) = Complex.exp ((t * Real.log p - t * Real.log q : ℝ) * Complex.I) := by
      rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
    ring
  rw [e]
  have := Real.one_sub_sq_div_two_le_cos (x := t * Real.log p - t * Real.log q)
  nlinarith

/-- **An inequality between the logarithm and the difference.** This is where the error bound comes from. -/
theorem fit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : p * (Real.log p - Real.log q) ^ 2 ≤ (p - q) ^ 2 / q := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  set u : ℝ := (Real.log p - Real.log q) / 2 with hu
  have e : p = q * Real.exp u ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * u = Real.log p - Real.log q by rw [hu]; push_cast; ring, Real.exp_sub, Real.exp_log h, Real.exp_log hq]
    field_simp
  have s : u ^ 2 ≤ Real.sinh u ^ 2 := by
    rw [← sq_abs u, ← sq_abs (Real.sinh u), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have x : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have d : p - q = q * (2 * Real.exp u * Real.sinh u) := by
    rw [Real.sinh_eq]
    linear_combination e + q * x
  have l : Real.log p - Real.log q = 2 * u := by rw [hu]; ring
  rw [d, l, le_div_iff₀ hq]
  calc _ = (4 * q ^ 2 * Real.exp u ^ 2) * u ^ 2 := by rw [e]; ring
    _ ≤ (4 * q ^ 2 * Real.exp u ^ 2) * Real.sinh u ^ 2 := by gcongr
    _ = _ := by ring

variable {C : Matrix ρ η ℂ} {V : Matrix ρ ρ ℂ} {p : ρ → ℝ}

omit [Fintype ρ] [DecidableEq ρ] in
/-- The length of a row, from the product of a matrix with its mirror image. -/
theorem row {κ : Type*} [Fintype κ] (A : Matrix ρ κ ℂ) (r : ρ) : ((∑ h, ‖A r h‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ) r r := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- What a matrix that is given in the states of sharp weight does to the state. -/
theorem rows (w : Weighs (C * Cᴴ) V p) (f : Matrix ρ ρ ℂ) (r : ρ) : ∑ h, ‖(f * (Vᴴ * C)) r h‖ ^ 2 = ∑ k, ‖f r k‖ ^ 2 * p k := by
  have x : (Vᴴ * C) * (Vᴴ * C)ᴴ = Matrix.diagonal fun k => (p k : ℂ) := by
    calc _ = Vᴴ * (C * Cᴴ) * V := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Vᴴ * V) * Matrix.diagonal (fun k => (p k : ℂ)) * (Vᴴ * V) := by rw [w.is]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [w.right, Matrix.one_mul, Matrix.mul_one]
  apply Complex.ofReal_injective
  rw [row, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Vᴴ * C), x, ← Matrix.mul_assoc, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- How far the first part is from having the weights `σ` in the given states, at the state `r`. -/
noncomputable def off (C : Matrix ρ η ℂ) (σ : ρ → ℝ) (r : ρ) : ℝ := (∑ s, ‖(C * Cᴴ - Matrix.diagonal fun r => (σ r : ℂ)) r s‖ ^ 2) / σ r

theorem off_nonneg (C : Matrix ρ η ℂ) {σ : ρ → ℝ} (pos : ∀ r, 0 ≤ σ r) (r : ρ) : 0 ≤ off C σ r := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pos r)

/-- The next theorem, for each state `r` of the first part. -/
theorem each (w : Weighs (C * Cᴴ) V p) {σ : ρ → ℝ} (pos : ∀ r, 0 ≤ σ r) (covers : ∀ r, σ r = 0 → ∀ h, C r h = 0) (t : ℝ) (r : ρ) : ∑ h, ‖(own V p t * C - given σ t * C) r h‖ ^ 2 ≤ t ^ 2 * off C σ r := by
  have c : C = V * (Vᴴ * C) := by rw [← Matrix.mul_assoc, w.left, Matrix.one_mul]
  set f : Matrix ρ ρ ℂ := fun r k => V r k * (phase (p k) t - phase (σ r) t) with hf
  have e : own V p t * C - given σ t * C = f * (Vᴴ * C) := by
    have a : own V p t * C = (V * Matrix.diagonal fun k => phase (p k) t) * (Vᴴ * C) := by simp only [own, Matrix.mul_assoc]
    have b : given σ t * C = (given σ t * V) * (Vᴴ * C) := by rw [Matrix.mul_assoc, ← c]
    rw [a, b, ← Matrix.sub_mul]
    congr 1
    ext r k
    rw [Matrix.sub_apply, Matrix.mul_diagonal, given, Matrix.diagonal_mul, hf]
    ring
  have diff : ∀ r, ∑ s, ‖(C * Cᴴ - Matrix.diagonal fun r => (σ r : ℂ)) r s‖ ^ 2 = ∑ k, ‖V r k‖ ^ 2 * (p k - σ r) ^ 2 := fun r => by
    set g : Matrix ρ ρ ℂ := fun q k => V q k * (p k - σ q) with hg
    have h : C * Cᴴ - Matrix.diagonal (fun r => (σ r : ℂ)) = g * Vᴴ := by
      have a : Matrix.diagonal (fun r => (σ r : ℂ)) = (Matrix.diagonal (fun r => (σ r : ℂ)) * V) * Vᴴ := by rw [Matrix.mul_assoc, w.left, Matrix.mul_one]
      rw [w.is, a, ← Matrix.sub_mul]
      congr 1
      ext q k
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hg]
      ring
    apply Complex.ofReal_injective
    rw [row, h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, w.right, Matrix.one_mul, ← row]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg]
    simp only [norm_mul, mul_pow]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [off, e, rows w]
  rcases (pos r).eq_or_lt with z | z
  · have n : ∑ k, ‖V r k‖ ^ 2 * p k = 0 := by
      rw [← rows w, ← c]
      exact Finset.sum_eq_zero fun h _ => by rw [covers r z.symm h]; simp
    have n' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (sq_nonneg ‖V r k‖) (w.pos k)).mp n
    rw [← z, div_zero, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
    rw [hf]
    simp only [norm_mul, mul_pow]
    linear_combination ‖phase (p k) t - phase (σ r) t‖ ^ 2 * n' k hk
  · rw [diff, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hf]
    simp only [norm_mul, mul_pow]
    calc _ ≤ ‖V r k‖ ^ 2 * (t ^ 2 * (Real.log (p k) - Real.log (σ r)) ^ 2) * p k := by
          have := w.pos k
          gcongr
          exact apart _ _ _
      _ = t ^ 2 * (‖V r k‖ ^ 2 * (p k * (Real.log (p k) - Real.log (σ r)) ^ 2)) := by ring
      _ ≤ t ^ 2 * (‖V r k‖ ^ 2 * ((p k - σ r) ^ 2 / σ r)) := by
          gcongr
          exact fit (w.pos k) z
      _ = _ := by ring

/-- **The own time is stable.** Take any state of a pair and any weights `σ`. Let the first part move by its own movement for the time `t`, or by the movement that belongs to the weights `σ`. The two results differ by at most `|t|` times the root of the sum of `off C σ`. The only demand is that `σ` is not zero where the state is not. Nothing has to commute. -/
theorem nearly (w : Weighs (C * Cᴴ) V p) {σ : ρ → ℝ} (pos : ∀ r, 0 ≤ σ r) (covers : ∀ r, σ r = 0 → ∀ h, C r h = 0) (t : ℝ) : size (own V p t * C - given σ t * C) ^ 2 ≤ t ^ 2 * ∑ r, off C σ r := by
  rw [size_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => each w pos covers t r

/-- The own movement respects everything that the first part respects. -/
theorem respects (w : Weighs (C * Cᴴ) V p) {D : Matrix ρ ρ ℂ} (com : C * Cᴴ * D = D * (C * Cᴴ)) (t : ℝ) : own V p t * D = D * own V p t := by
  have h : Matrix.diagonal (fun k => (p k : ℂ)) * (Vᴴ * D * V) = (Vᴴ * D * V) * Matrix.diagonal fun k => (p k : ℂ) := by
    have a : Matrix.diagonal (fun k => (p k : ℂ)) = Vᴴ * (C * Cᴴ) * V := by
      calc _ = (Vᴴ * V) * Matrix.diagonal (fun k => (p k : ℂ)) * (Vᴴ * V) := by rw [w.right, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [w.is]; simp only [Matrix.mul_assoc]
    calc _ = Vᴴ * ((C * Cᴴ) * (V * Vᴴ) * D) * V := by rw [a]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * (D * (V * Vᴴ) * (C * Cᴴ)) * V := by rw [w.left, Matrix.mul_one, Matrix.mul_one, com]
      _ = _ := by rw [a]; simp only [Matrix.mul_assoc]
  have g : Matrix.diagonal (fun k => phase (p k) t) * (Vᴴ * D * V) = (Vᴴ * D * V) * Matrix.diagonal fun k => phase (p k) t := by
    ext k l
    have e := congrFun (congrFun h k) l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e ⊢
    by_cases x : (Vᴴ * D * V) k l = 0
    · rw [x, mul_zero, zero_mul]
    · have : p k = p l := Complex.ofReal_injective (mul_right_cancel₀ x (e.trans (mul_comm _ _)))
      rw [this, mul_comm]
  calc _ = V * (Matrix.diagonal (fun k => phase (p k) t) * (Vᴴ * D * V)) * Vᴴ := by
        rw [own, show V * (Matrix.diagonal (fun k => phase (p k) t) * (Vᴴ * D * V)) * Vᴴ = V * Matrix.diagonal (fun k => phase (p k) t) * Vᴴ * D * (V * Vᴴ) by simp only [Matrix.mul_assoc], w.left, Matrix.mul_one]
    _ = (V * Vᴴ) * D * (V * Matrix.diagonal (fun k => phase (p k) t) * Vᴴ) := by rw [g]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [w.left, Matrix.one_mul, own]

/-- **What the first part does forwards, the second part can undo.** The own movement of the first part does the same to the state as a movement of the second part by the same weights. This holds for every state of every pair. So the state is unchanged if the two parts move in opposite directions. -/
theorem across [DecidableEq η] (w : Weighs (C * Cᴴ) V p) {U : Matrix η η ℂ} {q : η → ℝ} (v : Weighs (Cᴴ * C) U q) (t : ℝ) : own V p t * C = C * own U q t := by
  set X : Matrix ρ η ℂ := Vᴴ * C * U with hX
  have c : C = V * X * Uᴴ := by
    calc _ = (V * Vᴴ) * C * (U * Uᴴ) := by rw [w.left, v.left, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hX]; simp only [Matrix.mul_assoc]
  have h : Matrix.diagonal (fun k => (p k : ℂ)) * X = X * Matrix.diagonal fun l => (q l : ℂ) := by
    have a : Matrix.diagonal (fun k => (p k : ℂ)) = Vᴴ * (C * Cᴴ) * V := by
      calc _ = (Vᴴ * V) * Matrix.diagonal (fun k => (p k : ℂ)) * (Vᴴ * V) := by rw [w.right, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [w.is]; simp only [Matrix.mul_assoc]
    have b : Matrix.diagonal (fun k => (q k : ℂ)) = Uᴴ * (Cᴴ * C) * U := by
      calc _ = (Uᴴ * U) * Matrix.diagonal (fun k => (q k : ℂ)) * (Uᴴ * U) := by rw [v.right, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [v.is]; simp only [Matrix.mul_assoc]
    calc _ = Vᴴ * C * Cᴴ * (V * Vᴴ) * C * U := by rw [a, hX]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * C * (U * Uᴴ) * Cᴴ * C * U := by rw [w.left, v.left, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by rw [b, hX]; simp only [Matrix.mul_assoc]
  have g : Matrix.diagonal (fun k => phase (p k) t) * X = X * Matrix.diagonal fun l => phase (q l) t := by
    ext k l
    have e := congrFun (congrFun h k) l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e ⊢
    by_cases x : X k l = 0
    · rw [x, mul_zero, zero_mul]
    · have : p k = q l := Complex.ofReal_injective (mul_right_cancel₀ x (e.trans (mul_comm _ _)))
      rw [this, mul_comm]
  calc _ = V * Matrix.diagonal (fun k => phase (p k) t) * (Vᴴ * V) * X * Uᴴ := by conv_lhs => rw [c, own]
                                                                                  simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun k => phase (p k) t) * X) * Uᴴ := by rw [w.right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * X * (Uᴴ * U) * Matrix.diagonal (fun l => phase (q l) t) * Uᴴ := by rw [g, v.right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by conv_rhs => rw [c, own]
                simp only [Matrix.mul_assoc]

#print axioms weighs
#print axioms size_sq
#print axioms size_nonneg
#print axioms size_le
#print axioms apart
#print axioms fit
#print axioms row
#print axioms rows
#print axioms off_nonneg
#print axioms each
#print axioms nearly
#print axioms respects
#print axioms across
end Nearly
