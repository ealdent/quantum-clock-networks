import Curvature

/- **Einstein's equations around an axis, with matter.** The file on curvature has the metric of the waves alone. If clocks bend the spacetime, the rate of time and the lengths outwards are two different functions. So this file takes any metric in four dimensions without mixed terms, whose four lengths depend on the time and the distance only. It computes the Christoffel symbols and Einstein's tensor from the usual definitions. -/
namespace Lapse
open Curvature
open Filter Topology

/-- Einstein's tensor. -/
noncomputable def einstein (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ricci g j k x - (∑ i, ∑ l, (g x)⁻¹ i l * ricci g i l x) / 2 * g x j k

/-- The signs of the four directions: one time, three lengths. -/
def sign : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by fin_cases i <;> norm_num [sign]

/-- A metric without mixed terms. The function `A i` is the logarithm of the length of the step `i`. -/
noncomputable def plain (A : Fin 4 → ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => sign i * Real.exp (2 * A i (x 0) (x 1))

/-- The functions `A` with their first derivatives `P` in time and `Q` outwards, and the second ones `R`, `W` and `U`. -/
structure Smooth (A P Q R W U : Fin 4 → ℝ → ℝ → ℝ) : Prop where
  first : ∀ i, Two (A i) (P i) (Q i)
  time : ∀ i, Two (P i) (R i) (W i)
  space : ∀ i, Two (Q i) (W i) (U i)

variable {A P Q R W U : Fin 4 → ℝ → ℝ → ℝ}

/-- The first derivative of `A i` in the direction `m`. -/
def slope (P Q : Fin 4 → ℝ → ℝ → ℝ) (m i : Fin 4) (t r : ℝ) : ℝ := ![P i t r, Q i t r, 0, 0] m

/-- The Christoffel symbols of such a metric. -/
noncomputable def symbol (A P Q : Fin 4 → ℝ → ℝ → ℝ) (i j k : Fin 4) (t r : ℝ) : ℝ :=
  (if i = k then slope P Q j i t r else 0) + (if i = j then slope P Q k i t r else 0) - if j = k then sign i * sign j * (Real.exp (2 * A j t r - 2 * A i t r) * slope P Q i j t r) else 0

theorem plain_two (h : Smooth A P Q R W U) (l k i : Fin 4) {x : Fin 4 → ℝ} (hx : 0 < x 1) :
    part i (fun y => plain A y l k) x = if l = k then sign l * (Real.exp (2 * A l (x 0) (x 1)) * (2 * slope P Q i l (x 0) (x 1))) else 0 := by
  split_ifs with e
  swap
  · have e' : (fun y => plain A y l k) = fun _ => 0 := funext fun y => Matrix.diagonal_apply_ne _ e
    rw [e', part, deriv_const]
  subst e
  have one : Two (fun t r => sign l * Real.exp (2 * A l t r)) (fun t r => sign l * (Real.exp (2 * A l t r) * (2 * P l t r))) (fun t r => sign l * (Real.exp (2 * A l t r) * (2 * Q l t r))) := fun t r hr =>
    ⟨((h.first l t r hr).1.const_mul 2).exp.const_mul _, ((h.first l t r hr).2.const_mul 2).exp.const_mul _⟩
  have e' : (fun y => plain A y l l) = fun y => sign l * Real.exp (2 * A l (y 0) (y 1)) := funext fun y => Matrix.diagonal_apply_eq _ _
  rw [e', part_two one i hx]
  fin_cases i <;> simp [slope]

theorem plain_inv (x : Fin 4 → ℝ) : (plain A x)⁻¹ = Matrix.diagonal fun i => sign i * Real.exp (-(2 * A i (x 0) (x 1))) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [plain, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [mul_mul_mul_comm, sign_sq, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **The Christoffel symbols.** -/
theorem symbols (h : Smooth A P Q R W U) (i j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : christoffel (plain A) i j k x = symbol A P Q i j k (x 0) (x 1) := by
  rw [christoffel, plain_inv, Finset.sum_eq_single i (fun l _ n => by rw [Matrix.diagonal_apply_ne _ n.symm, zero_div, zero_mul]) (fun n => absurd (Finset.mem_univ i) n)]
  rw [plain_two h _ _ _ hx, plain_two h _ _ _ hx, plain_two h _ _ _ hx, Matrix.diagonal_apply_eq, symbol, sub_eq_add_neg (2 * A j (x 0) (x 1)), Real.exp_add]
  have e : Real.exp (-(2 * A i (x 0) (x 1))) * Real.exp (2 * A i (x 0) (x 1)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have s := sign_sq i
  generalize Real.exp (-(2 * A i (x 0) (x 1))) = a at *
  have one : ∀ z, sign i * a / 2 * (sign i * (Real.exp (2 * A i (x 0) (x 1)) * (2 * z))) = z := fun z => by
    calc _ = (sign i * sign i) * (a * Real.exp (2 * A i (x 0) (x 1))) * z := by ring
      _ = z := by rw [s, e, one_mul, one_mul]
  rw [mul_sub, mul_add]
  congr 1
  · congr 1
    · split_ifs with c
      · exact one _
      · rw [mul_zero]
    · split_ifs with c
      · exact one _
      · rw [mul_zero]
  · split_ifs with c
    · ring
    · rw [mul_zero]

/-- The derivatives of the Christoffel symbols in the direction `m`. -/
noncomputable def symbol' (A P Q R W U : Fin 4 → ℝ → ℝ → ℝ) (m i j k : Fin 4) (t r : ℝ) : ℝ :=
  let s := fun m k i => ![![R i t r, W i t r, 0, 0] k, ![W i t r, U i t r, 0, 0] k, 0, 0] m
  (if i = k then s m j i else 0) + (if i = j then s m k i else 0) - if j = k then sign i * sign j * (Real.exp (2 * A j t r - 2 * A i t r) * (2 * slope P Q m j t r - 2 * slope P Q m i t r) * slope P Q i j t r + Real.exp (2 * A j t r - 2 * A i t r) * s m i j) else 0

theorem slope_two (h : Smooth A P Q R W U) (k i : Fin 4) : Two (slope P Q k i) (fun t r => ![R i t r, W i t r, 0, 0] k) fun t r => ![W i t r, U i t r, 0, 0] k := by
  fin_cases k
  · exact h.time i
  · exact h.space i
  · exact Two.zero
  · exact Two.zero

theorem symbol_two (h : Smooth A P Q R W U) (i j k : Fin 4) : Two (symbol A P Q i j k) (symbol' A P Q R W U 0 i j k) (symbol' A P Q R W U 1 i j k) := fun t r hr => by
  have a := slope_two h j i t r hr
  have b := slope_two h k i t r hr
  have c := slope_two h i j t r hr
  have p := h.first i t r hr
  have q := h.first j t r hr
  constructor
  · refine HasDerivAt.fun_sub (HasDerivAt.fun_add ?_ ?_) ?_
    · split_ifs
      · exact a.1
      · exact hasDerivAt_const _ _
    · split_ifs
      · exact b.1
      · exact hasDerivAt_const _ _
    · split_ifs
      · exact (((q.1.const_mul 2).fun_sub (p.1.const_mul 2)).exp.fun_mul c.1).const_mul _
      · exact hasDerivAt_const _ _
  · refine HasDerivAt.fun_sub (HasDerivAt.fun_add ?_ ?_) ?_
    · split_ifs
      · exact a.2
      · exact hasDerivAt_const _ _
    · split_ifs
      · exact b.2
      · exact hasDerivAt_const _ _
    · split_ifs
      · exact (((q.2.const_mul 2).fun_sub (p.2.const_mul 2)).exp.fun_mul c.2).const_mul _
      · exact hasDerivAt_const _ _

/-- The Ricci tensor of such a metric, in numbers. -/
theorem ricci_table (h : Smooth A P Q R W U) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) :
    ricci (plain A) j k x = ∑ i, (![symbol' A P Q R W U 0 i j k (x 0) (x 1), symbol' A P Q R W U 1 i j k (x 0) (x 1), 0, 0] i - ![symbol' A P Q R W U 0 i j i (x 0) (x 1), symbol' A P Q R W U 1 i j i (x 0) (x 1), 0, 0] k
      + ∑ p, (symbol A P Q i i p (x 0) (x 1) * symbol A P Q p j k (x 0) (x 1) - symbol A P Q i k p (x 0) (x 1) * symbol A P Q p j i (x 0) (x 1))) := by
  have d : ∀ m i j k, part m (christoffel (plain A) i j k) x = ![symbol' A P Q R W U 0 i j k (x 0) (x 1), symbol' A P Q R W U 1 i j k (x 0) (x 1), 0, 0] m := fun m i j k =>
    (part_congr (fun y hy => symbols h i j k y hy) m hx).trans (part_two (symbol_two h i j k) m hx)
  rw [ricci]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d, d]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [symbols h _ _ _ x hx, symbols h _ _ _ x hx, symbols h _ _ _ x hx, symbols h _ _ _ x hx]

/-- The part of Einstein's tensor for the energy at rest. -/
theorem at_rest (h : Smooth A P Q R W U) (x : Fin 4 → ℝ) (hx : 0 < x 1) : einstein (plain A) 0 0 x =
    Real.exp (2 * A 0 (x 0) (x 1) - 2 * A 1 (x 0) (x 1)) * -(U 2 (x 0) (x 1) + U 3 (x 0) (x 1) + Q 2 (x 0) (x 1) ^ 2 + Q 3 (x 0) (x 1) ^ 2 + Q 2 (x 0) (x 1) * Q 3 (x 0) (x 1) - Q 1 (x 0) (x 1) * (Q 2 (x 0) (x 1) + Q 3 (x 0) (x 1)))
      + (P 1 (x 0) (x 1) * P 2 (x 0) (x 1) + P 1 (x 0) (x 1) * P 3 (x 0) (x 1) + P 2 (x 0) (x 1) * P 3 (x 0) (x 1)) := by
  rw [einstein]
  simp only [plain_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [ricci_table h _ _ x hx, plain, Matrix.diagonal_apply_eq, Fin.sum_univ_four, symbol, symbol', slope, sign, Real.exp_sub, Real.exp_neg]
  have p := fun i => (Real.exp_pos (2 * A i (x 0) (x 1))).ne'
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  clear p
  generalize Real.exp (2 * A 0 (x 0) (x 1)) = a0 at *
  generalize Real.exp (2 * A 1 (x 0) (x 1)) = a1 at *
  generalize Real.exp (2 * A 2 (x 0) (x 1)) = a2 at *
  generalize Real.exp (2 * A 3 (x 0) (x 1)) = a3 at *
  simp
  field_simp
  ring

/-- The part of Einstein's tensor for the pressure outwards. -/
theorem outwards (h : Smooth A P Q R W U) (x : Fin 4 → ℝ) (hx : 0 < x 1) : einstein (plain A) 1 1 x =
    Real.exp (2 * A 1 (x 0) (x 1) - 2 * A 0 (x 0) (x 1)) * -(R 2 (x 0) (x 1) + R 3 (x 0) (x 1) + P 2 (x 0) (x 1) ^ 2 + P 3 (x 0) (x 1) ^ 2 + P 2 (x 0) (x 1) * P 3 (x 0) (x 1) - P 0 (x 0) (x 1) * (P 2 (x 0) (x 1) + P 3 (x 0) (x 1)))
      + (Q 0 (x 0) (x 1) * Q 2 (x 0) (x 1) + Q 0 (x 0) (x 1) * Q 3 (x 0) (x 1) + Q 2 (x 0) (x 1) * Q 3 (x 0) (x 1)) := by
  rw [einstein]
  simp only [plain_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [ricci_table h _ _ x hx, plain, Matrix.diagonal_apply_eq, Fin.sum_univ_four, symbol, symbol', slope, sign, Real.exp_sub, Real.exp_neg]
  have p := fun i => (Real.exp_pos (2 * A i (x 0) (x 1))).ne'
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  clear p
  generalize Real.exp (2 * A 0 (x 0) (x 1)) = a0 at *
  generalize Real.exp (2 * A 1 (x 0) (x 1)) = a1 at *
  generalize Real.exp (2 * A 2 (x 0) (x 1)) = a2 at *
  generalize Real.exp (2 * A 3 (x 0) (x 1)) = a3 at *
  simp
  field_simp
  ring

/-- The part of Einstein's tensor for the energy that flows outwards. -/
theorem flow (h : Smooth A P Q R W U) (x : Fin 4 → ℝ) (hx : 0 < x 1) : einstein (plain A) 0 1 x =
    -(W 2 (x 0) (x 1) + W 3 (x 0) (x 1)) + Q 0 (x 0) (x 1) * (P 2 (x 0) (x 1) + P 3 (x 0) (x 1)) + P 1 (x 0) (x 1) * (Q 2 (x 0) (x 1) + Q 3 (x 0) (x 1)) - P 2 (x 0) (x 1) * Q 2 (x 0) (x 1) - P 3 (x 0) (x 1) * Q 3 (x 0) (x 1) := by
  rw [einstein]
  simp only [plain_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [ricci_table h _ _ x hx, plain, Fin.sum_univ_four, symbol, symbol', slope, sign, Real.exp_sub, Real.exp_neg]
  have p := fun i => (Real.exp_pos (2 * A i (x 0) (x 1))).ne'
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  clear p
  generalize Real.exp (2 * A 0 (x 0) (x 1)) = a0 at *
  generalize Real.exp (2 * A 1 (x 0) (x 1)) = a1 at *
  generalize Real.exp (2 * A 2 (x 0) (x 1)) = a2 at *
  generalize Real.exp (2 * A 3 (x 0) (x 1)) = a3 at *
  simp
  field_simp
  ring

#print axioms sign_sq
#print axioms plain_two
#print axioms plain_inv
#print axioms symbols
#print axioms slope_two
#print axioms symbol_two
#print axioms ricci_table
#print axioms at_rest
#print axioms outwards
#print axioms flow
end Lapse
