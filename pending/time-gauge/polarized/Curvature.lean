import Clockrate

/- **The spacetime of the pulse solves Einstein's equations.** This file defines the Christoffel symbols and the Ricci tensor of a metric in four dimensions by the usual formulas, with partial derivatives. It proves that the Ricci tensor of the metric `e^H (e^γ (-dτ² + dρ²) + ρ² dφ²) + e^{-H} dz²` vanishes away from the axis, if `H` is a cylinder wave and `γ` obeys its two equations. The pulse is such a case. -/
namespace Curvature
open Fleet Pulses Clockrate
open Filter Topology

/-- The partial derivative in the direction `i`. -/
noncomputable def part (i : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := deriv (fun s => F (Function.update x i s)) (x i)

/-- The Christoffel symbols of a metric. The first index is the upper one. -/
noncomputable def christoffel (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (i j k : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ l, (g x)⁻¹ i l / 2 * (part j (fun y => g y l k) x + part k (fun y => g y l j) x - part l (fun y => g y j k) x)

/-- The Ricci tensor. -/
noncomputable def ricci (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (part i (christoffel g i j k) x - part k (christoffel g i j i) x + ∑ p, (christoffel g i i p x * christoffel g p j k x - christoffel g i k p x * christoffel g p j i x))

/-- The derivatives of a function of the time and the distance, away from the axis. -/
def Two (f f0 f1 : ℝ → ℝ → ℝ) : Prop := ∀ t r, 0 < r → HasDerivAt (fun s => f s r) (f0 t r) t ∧ HasDerivAt (fun s => f t s) (f1 t r) r

theorem part_congr {F G : (Fin 4 → ℝ) → ℝ} (h : ∀ y, 0 < y 1 → F y = G y) (i : Fin 4) {x : Fin 4 → ℝ} (hx : 0 < x 1) : part i F x = part i G x := by
  refine EventuallyEq.deriv_eq ?_
  by_cases e : i = 1
  · subst e
    filter_upwards [lt_mem_nhds hx] with s hs
    exact h _ (by rwa [Function.update_self])
  · refine Eventually.of_forall fun s => h _ ?_
    rwa [Function.update_of_ne (Ne.symm e)]

/-- The partial derivatives of a function of the time and the distance. -/
theorem part_two {f f0 f1 : ℝ → ℝ → ℝ} (h : Two f f0 f1) (i : Fin 4) {x : Fin 4 → ℝ} (hx : 0 < x 1) : part i (fun y => f (y 0) (y 1)) x = ![f0 (x 0) (x 1), f1 (x 0) (x 1), 0, 0] i := by
  obtain ⟨a, b⟩ := h (x 0) (x 1) hx
  fin_cases i
  · simpa [part] using a.deriv
  · simpa [part] using b.deriv
  · simp [part]
  · simp [part]

theorem Two.zero : Two (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := fun _ _ _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- A cylinder wave `H` with the function `γ`: the first derivatives `P` and `Q` of `H`, the second ones `R`, `W` and `U`, and Einstein's equations. -/
structure Wave (H γ P Q R W U : ℝ → ℝ → ℝ) : Prop where
  first : Two H P Q
  time : Two P R W
  space : Two Q W U
  wave : ∀ t r, 0 < r → R t r = U t r + Q t r / r
  rate : Two γ (fun t r => r * (P t r * Q t r)) (fun t r => r / 2 * (P t r ^ 2 + Q t r ^ 2))

/-- The metric in the coordinates `τ, ρ, φ, z`. -/
noncomputable def metric (H γ : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (H (x 0) (x 1) + γ (x 0) (x 1)), Real.exp (H (x 0) (x 1) + γ (x 0) (x 1)), x 1 ^ 2 * Real.exp (H (x 0) (x 1)), Real.exp (-H (x 0) (x 1))]

variable {H γ P Q R W U : ℝ → ℝ → ℝ}

/-- The Christoffel symbols of this metric, written out. -/
noncomputable def table (H γ P Q : ℝ → ℝ → ℝ) (i j k : Fin 4) (t r : ℝ) : ℝ :=
  let a := (P t r + r * (P t r * Q t r)) / 2
  let b := (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2)) / 2
  let E := r ^ 2 * Real.exp (-γ t r)
  let G := Real.exp (-(2 * H t r) - γ t r)
  (![!![a, b, 0, 0; b, a, 0, 0; 0, 0, P t r / 2 * E, 0; 0, 0, 0, -(P t r / 2) * G],
    !![b, a, 0, 0; a, b, 0, 0; 0, 0, -((Q t r / 2 + 1 / r) * E), 0; 0, 0, 0, Q t r / 2 * G],
    !![0, 0, P t r / 2, 0; 0, 0, Q t r / 2 + 1 / r, 0; P t r / 2, Q t r / 2 + 1 / r, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, -(P t r / 2); 0, 0, 0, -(Q t r / 2); 0, 0, 0, 0; -(P t r / 2), -(Q t r / 2), 0, 0]] : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) i j k

/-- The derivatives of the entries of the metric. -/
noncomputable def slopes (H γ P Q : ℝ → ℝ → ℝ) (l i : Fin 4) (t r : ℝ) : ℝ :=
  (!![-(Real.exp (H t r + γ t r) * (P t r + r * (P t r * Q t r))), -(Real.exp (H t r + γ t r) * (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2))), 0, 0;
      Real.exp (H t r + γ t r) * (P t r + r * (P t r * Q t r)), Real.exp (H t r + γ t r) * (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2)), 0, 0;
      r ^ 2 * (Real.exp (H t r) * P t r), 2 * r * Real.exp (H t r) + r ^ 2 * (Real.exp (H t r) * Q t r), 0, 0;
      Real.exp (-H t r) * -P t r, Real.exp (-H t r) * -Q t r, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) l i

theorem metric_two (h : Wave H γ P Q R W U) (l k i : Fin 4) {x : Fin 4 → ℝ} (hx : 0 < x 1) :
    part i (fun y => metric H γ y l k) x = if l = k then slopes H γ P Q l i (x 0) (x 1) else 0 := by
  split_ifs with e
  swap
  · have e' : (fun y => metric H γ y l k) = fun _ => 0 := funext fun y => Matrix.diagonal_apply_ne _ e
    rw [e', part, deriv_const]
  subst e
  have one : Two (fun t r => Real.exp (H t r + γ t r)) (fun t r => Real.exp (H t r + γ t r) * (P t r + r * (P t r * Q t r))) (fun t r => Real.exp (H t r + γ t r) * (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2))) := fun t r hr =>
    ⟨((h.first t r hr).1.add (h.rate t r hr).1).exp, ((h.first t r hr).2.add (h.rate t r hr).2).exp⟩
  have two : Two (fun t r => r ^ 2 * Real.exp (H t r)) (fun t r => r ^ 2 * (Real.exp (H t r) * P t r)) (fun t r => 2 * r * Real.exp (H t r) + r ^ 2 * (Real.exp (H t r) * Q t r)) := fun t r hr =>
    ⟨(h.first t r hr).1.exp.const_mul _, by simpa using (hasDerivAt_pow 2 r).fun_mul (h.first t r hr).2.exp⟩
  have three : Two (fun t r => Real.exp (-H t r)) (fun t r => Real.exp (-H t r) * -P t r) (fun t r => Real.exp (-H t r) * -Q t r) := fun t r hr =>
    ⟨(h.first t r hr).1.fun_neg.exp, (h.first t r hr).2.fun_neg.exp⟩
  have zero : Two (fun t r => -Real.exp (H t r + γ t r)) (fun t r => -(Real.exp (H t r + γ t r) * (P t r + r * (P t r * Q t r)))) (fun t r => -(Real.exp (H t r + γ t r) * (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2)))) := fun t r hr =>
    ⟨(one t r hr).1.fun_neg, (one t r hr).2.fun_neg⟩
  fin_cases l
  · refine (part_two zero i hx).trans ?_
    fin_cases i <;> rfl
  · refine (part_two one i hx).trans ?_
    fin_cases i <;> rfl
  · refine (part_two two i hx).trans ?_
    fin_cases i <;> rfl
  · refine (part_two three i hx).trans ?_
    fin_cases i <;> rfl

theorem metric_inv (x : Fin 4 → ℝ) (hx : 0 < x 1) : (metric H γ x)⁻¹ = Matrix.diagonal ![-Real.exp (-(H (x 0) (x 1) + γ (x 0) (x 1))), Real.exp (-(H (x 0) (x 1) + γ (x 0) (x 1))), (x 1 ^ 2)⁻¹ * Real.exp (-H (x 0) (x 1)), Real.exp (H (x 0) (x 1))] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [metric, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [neg_mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · have : x 1 ≠ 0 := hx.ne'
    simp [Real.exp_neg]
    field_simp
  · simp [← Real.exp_add]

/-- **The Christoffel symbols.** -/
theorem symbols (h : Wave H γ P Q R W U) (i j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : christoffel (metric H γ) i j k x = table H γ P Q i j k (x 0) (x 1) := by
  have r0 : x 1 ≠ 0 := hx.ne'
  rw [christoffel, metric_inv x hx, Finset.sum_eq_single i (fun l _ n => by rw [Matrix.diagonal_apply_ne _ n.symm, zero_div, zero_mul]) (fun n => absurd (Finset.mem_univ i) n)]
  rw [metric_two h _ _ _ hx, metric_two h _ _ _ hx, metric_two h _ _ _ hx, Matrix.diagonal_apply_eq]
  have p1 := (Real.exp_pos (H (x 0) (x 1))).ne'
  have p2 := (Real.exp_pos (γ (x 0) (x 1))).ne'
  have e1 : Real.exp (H (x 0) (x 1) + γ (x 0) (x 1)) = Real.exp (H (x 0) (x 1)) * Real.exp (γ (x 0) (x 1)) := Real.exp_add _ _
  have e2 : Real.exp (-(2 * H (x 0) (x 1)) - γ (x 0) (x 1)) = (Real.exp (H (x 0) (x 1)))⁻¹ * (Real.exp (H (x 0) (x 1)))⁻¹ * (Real.exp (γ (x 0) (x 1)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (-(H (x 0) (x 1) + γ (x 0) (x 1))) = (Real.exp (H (x 0) (x 1)))⁻¹ * (Real.exp (γ (x 0) (x 1)))⁻¹ := by rw [Real.exp_neg, e1, mul_inv]
  have e4 := Real.exp_neg (H (x 0) (x 1))
  have e5 := Real.exp_neg (γ (x 0) (x 1))
  simp only [table, slopes, e1, e2, e3, e4, e5]
  generalize Real.exp (H (x 0) (x 1)) = a at *
  generalize Real.exp (γ (x 0) (x 1)) = b at *
  generalize P (x 0) (x 1) = p at *
  generalize Q (x 0) (x 1) = q at *
  generalize x 1 = r at *
  clear h e1 e2 e3 e4 e5
  fin_cases i
  · fin_cases j <;> fin_cases k <;> simp <;> field_simp
  · fin_cases j <;> fin_cases k <;> simp <;> field_simp
    ring
  · fin_cases j <;> fin_cases k <;> simp <;> field_simp <;> ring
  · fin_cases j <;> fin_cases k <;> simp <;> field_simp

/-- The time derivatives of the Christoffel symbols. -/
noncomputable def tableT (H γ P Q R W : ℝ → ℝ → ℝ) (i j k : Fin 4) (t r : ℝ) : ℝ :=
  let a := (R t r + r * (R t r * Q t r + P t r * W t r)) / 2
  let b := (W t r + r / 2 * (2 * P t r * R t r + 2 * Q t r * W t r)) / 2
  let E := r ^ 2 * Real.exp (-γ t r)
  let E' := r ^ 2 * (Real.exp (-γ t r) * -(r * (P t r * Q t r)))
  let G := Real.exp (-(2 * H t r) - γ t r)
  let G' := Real.exp (-(2 * H t r) - γ t r) * (-(2 * P t r) - r * (P t r * Q t r))
  (![!![a, b, 0, 0; b, a, 0, 0; 0, 0, R t r / 2 * E + P t r / 2 * E', 0; 0, 0, 0, -(R t r / 2) * G + -(P t r / 2) * G'],
    !![b, a, 0, 0; a, b, 0, 0; 0, 0, -(W t r / 2 * E + (Q t r / 2 + 1 / r) * E'), 0; 0, 0, 0, W t r / 2 * G + Q t r / 2 * G'],
    !![0, 0, R t r / 2, 0; 0, 0, W t r / 2, 0; R t r / 2, W t r / 2, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, -(R t r / 2); 0, 0, 0, -(W t r / 2); 0, 0, 0, 0; -(R t r / 2), -(W t r / 2), 0, 0]] : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) i j k

/-- The derivatives of the Christoffel symbols outwards. -/
noncomputable def tableR (H γ P Q W U : ℝ → ℝ → ℝ) (i j k : Fin 4) (t r : ℝ) : ℝ :=
  let a := (W t r + (P t r * Q t r + r * (W t r * Q t r + P t r * U t r))) / 2
  let b := (U t r + (1 / 2 * (P t r ^ 2 + Q t r ^ 2) + r / 2 * (2 * P t r * W t r + 2 * Q t r * U t r))) / 2
  let E := r ^ 2 * Real.exp (-γ t r)
  let E' := 2 * r * Real.exp (-γ t r) + r ^ 2 * (Real.exp (-γ t r) * -(r / 2 * (P t r ^ 2 + Q t r ^ 2)))
  let G := Real.exp (-(2 * H t r) - γ t r)
  let G' := Real.exp (-(2 * H t r) - γ t r) * (-(2 * Q t r) - r / 2 * (P t r ^ 2 + Q t r ^ 2))
  (![!![a, b, 0, 0; b, a, 0, 0; 0, 0, W t r / 2 * E + P t r / 2 * E', 0; 0, 0, 0, -(W t r / 2) * G + -(P t r / 2) * G'],
    !![b, a, 0, 0; a, b, 0, 0; 0, 0, -((U t r / 2 + -(r ^ 2)⁻¹) * E + (Q t r / 2 + 1 / r) * E'), 0; 0, 0, 0, U t r / 2 * G + Q t r / 2 * G'],
    !![0, 0, W t r / 2, 0; 0, 0, U t r / 2 + -(r ^ 2)⁻¹, 0; W t r / 2, U t r / 2 + -(r ^ 2)⁻¹, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, -(W t r / 2); 0, 0, 0, -(U t r / 2); 0, 0, 0, 0; -(W t r / 2), -(U t r / 2), 0, 0]] : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) i j k

theorem table_two (h : Wave H γ P Q R W U) (i j k : Fin 4) : Two (table H γ P Q i j k) (tableT H γ P Q R W i j k) (tableR H γ P Q W U i j k) := by
  have z := Two.zero
  have p2 : Two (fun t r => P t r / 2) (fun t r => R t r / 2) (fun t r => W t r / 2) := fun t r hr => ⟨(h.time t r hr).1.div_const 2, (h.time t r hr).2.div_const 2⟩
  have q2 : Two (fun t r => Q t r / 2) (fun t r => W t r / 2) (fun t r => U t r / 2) := fun t r hr => ⟨(h.space t r hr).1.div_const 2, (h.space t r hr).2.div_const 2⟩
  have q3 : Two (fun t r => Q t r / 2 + 1 / r) (fun t r => W t r / 2) (fun t r => U t r / 2 + -(r ^ 2)⁻¹) := fun t r hr => ⟨(q2 t r hr).1.add_const _, (q2 t r hr).2.fun_add ((hasDerivAt_inv hr.ne').congr_of_eventuallyEq (Eventually.of_forall fun y => one_div y))⟩
  have p2' : Two (fun t r => -(P t r / 2)) (fun t r => -(R t r / 2)) (fun t r => -(W t r / 2)) := fun t r hr => ⟨(p2 t r hr).1.fun_neg, (p2 t r hr).2.fun_neg⟩
  have q2' : Two (fun t r => -(Q t r / 2)) (fun t r => -(W t r / 2)) (fun t r => -(U t r / 2)) := fun t r hr => ⟨(q2 t r hr).1.fun_neg, (q2 t r hr).2.fun_neg⟩
  have a : Two (fun t r => (P t r + r * (P t r * Q t r)) / 2) (fun t r => (R t r + r * (R t r * Q t r + P t r * W t r)) / 2) (fun t r => (W t r + (P t r * Q t r + r * (W t r * Q t r + P t r * U t r))) / 2) := fun t r hr => by
    obtain ⟨p, p'⟩ := h.time t r hr
    obtain ⟨q, q'⟩ := h.space t r hr
    exact ⟨(p.fun_add ((p.fun_mul q).const_mul r)).div_const 2, by simpa using (p'.fun_add ((hasDerivAt_id r).fun_mul (p'.fun_mul q'))).div_const 2⟩
  have b : Two (fun t r => (Q t r + r / 2 * (P t r ^ 2 + Q t r ^ 2)) / 2) (fun t r => (W t r + r / 2 * (2 * P t r * R t r + 2 * Q t r * W t r)) / 2) (fun t r => (U t r + (1 / 2 * (P t r ^ 2 + Q t r ^ 2) + r / 2 * (2 * P t r * W t r + 2 * Q t r * U t r))) / 2) := fun t r hr => by
    obtain ⟨p, p'⟩ := h.time t r hr
    obtain ⟨q, q'⟩ := h.space t r hr
    exact ⟨by simpa using (q.fun_add (((p.fun_pow 2).fun_add (q.fun_pow 2)).const_mul (r / 2))).div_const 2, by simpa using (q'.fun_add (((hasDerivAt_id r).div_const 2).fun_mul ((p'.fun_pow 2).fun_add (q'.fun_pow 2)))).div_const 2⟩
  have E : Two (fun t r => r ^ 2 * Real.exp (-γ t r)) (fun t r => r ^ 2 * (Real.exp (-γ t r) * -(r * (P t r * Q t r)))) (fun t r => 2 * r * Real.exp (-γ t r) + r ^ 2 * (Real.exp (-γ t r) * -(r / 2 * (P t r ^ 2 + Q t r ^ 2)))) := fun t r hr =>
    ⟨(h.rate t r hr).1.fun_neg.exp.const_mul _, by simpa using (hasDerivAt_pow 2 r).fun_mul (h.rate t r hr).2.fun_neg.exp⟩
  have G : Two (fun t r => Real.exp (-(2 * H t r) - γ t r)) (fun t r => Real.exp (-(2 * H t r) - γ t r) * (-(2 * P t r) - r * (P t r * Q t r))) (fun t r => Real.exp (-(2 * H t r) - γ t r) * (-(2 * Q t r) - r / 2 * (P t r ^ 2 + Q t r ^ 2))) := fun t r hr =>
    ⟨(((h.first t r hr).1.const_mul 2).fun_neg.fun_sub (h.rate t r hr).1).exp, (((h.first t r hr).2.const_mul 2).fun_neg.fun_sub (h.rate t r hr).2).exp⟩
  have pE := fun t r hr => And.intro ((p2 t r hr).1.fun_mul (E t r hr).1) ((p2 t r hr).2.fun_mul (E t r hr).2)
  have qE := fun t r hr => And.intro ((q3 t r hr).1.fun_mul (E t r hr).1).fun_neg ((q3 t r hr).2.fun_mul (E t r hr).2).fun_neg
  have pG := fun t r hr => And.intro ((p2' t r hr).1.fun_mul (G t r hr).1) ((p2' t r hr).2.fun_mul (G t r hr).2)
  have qG := fun t r hr => And.intro ((q2 t r hr).1.fun_mul (G t r hr).1) ((q2 t r hr).2.fun_mul (G t r hr).2)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact z | exact a | exact b | exact p2 | exact q3 | exact p2' | exact q2' | exact pE | exact qE | exact pG | exact qG

/-- The Ricci tensor of this metric, in numbers. -/
theorem ricci_table (h : Wave H γ P Q R W U) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) :
    ricci (metric H γ) j k x = ∑ i, (![tableT H γ P Q R W i j k (x 0) (x 1), tableR H γ P Q W U i j k (x 0) (x 1), 0, 0] i - ![tableT H γ P Q R W i j i (x 0) (x 1), tableR H γ P Q W U i j i (x 0) (x 1), 0, 0] k
      + ∑ p, (table H γ P Q i i p (x 0) (x 1) * table H γ P Q p j k (x 0) (x 1) - table H γ P Q i k p (x 0) (x 1) * table H γ P Q p j i (x 0) (x 1))) := by
  have d : ∀ m i j k, part m (christoffel (metric H γ) i j k) x = ![tableT H γ P Q R W i j k (x 0) (x 1), tableR H γ P Q W U i j k (x 0) (x 1), 0, 0] m := fun m i j k =>
    (part_congr (fun y hy => symbols h i j k y hy) m hx).trans (part_two (table_two h i j k) m hx)
  rw [ricci]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d, d]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [symbols h _ _ _ x hx, symbols h _ _ _ x hx, symbols h _ _ _ x hx, symbols h _ _ _ x hx]

theorem ricci_time (h : Wave H γ P Q R W U) (k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric H γ) 0 k x = 0 := by
  have r0 : x 1 ≠ 0 := hx.ne'
  rw [ricci_table h _ _ x hx]
  simp only [table, tableT, tableR, h.wave _ _ hx]
  generalize Real.exp (-γ (x 0) (x 1)) = e
  generalize Real.exp (-(2 * H (x 0) (x 1)) - γ (x 0) (x 1)) = f
  generalize P (x 0) (x 1) = p at *
  generalize Q (x 0) (x 1) = q at *
  generalize W (x 0) (x 1) = w at *
  generalize U (x 0) (x 1) = u at *
  generalize x 1 = r at *
  clear h
  fin_cases k <;> simp [Fin.sum_univ_four] <;> field_simp <;> ring
theorem ricci_space (h : Wave H γ P Q R W U) (k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric H γ) 1 k x = 0 := by
  have r0 : x 1 ≠ 0 := hx.ne'
  rw [ricci_table h _ _ x hx]
  simp only [table, tableT, tableR, h.wave _ _ hx]
  generalize Real.exp (-γ (x 0) (x 1)) = e
  generalize Real.exp (-(2 * H (x 0) (x 1)) - γ (x 0) (x 1)) = f
  generalize P (x 0) (x 1) = p at *
  generalize Q (x 0) (x 1) = q at *
  generalize W (x 0) (x 1) = w at *
  generalize U (x 0) (x 1) = u at *
  generalize x 1 = r at *
  clear h
  fin_cases k <;> simp [Fin.sum_univ_four] <;> field_simp <;> ring

theorem ricci_angle (h : Wave H γ P Q R W U) (k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric H γ) 2 k x = 0 := by
  have r0 : x 1 ≠ 0 := hx.ne'
  rw [ricci_table h _ _ x hx]
  simp only [table, tableT, tableR, h.wave _ _ hx]
  generalize Real.exp (-γ (x 0) (x 1)) = e
  generalize Real.exp (-(2 * H (x 0) (x 1)) - γ (x 0) (x 1)) = f
  generalize P (x 0) (x 1) = p at *
  generalize Q (x 0) (x 1) = q at *
  generalize W (x 0) (x 1) = w at *
  generalize U (x 0) (x 1) = u at *
  generalize x 1 = r at *
  clear h
  fin_cases k <;> simp [Fin.sum_univ_four]
  field_simp
  ring

theorem ricci_along (h : Wave H γ P Q R W U) (k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric H γ) 3 k x = 0 := by
  have r0 : x 1 ≠ 0 := hx.ne'
  rw [ricci_table h _ _ x hx]
  simp only [table, tableT, tableR, h.wave _ _ hx]
  generalize Real.exp (-γ (x 0) (x 1)) = e
  generalize Real.exp (-(2 * H (x 0) (x 1)) - γ (x 0) (x 1)) = f
  generalize P (x 0) (x 1) = p at *
  generalize Q (x 0) (x 1) = q at *
  generalize W (x 0) (x 1) = w at *
  generalize U (x 0) (x 1) = u at *
  generalize x 1 = r at *
  clear h
  fin_cases k <;> simp [Fin.sum_univ_four]
  field_simp
  ring

/-- **Einstein's equations in empty space**: the Ricci tensor vanishes at every event away from the axis. -/
theorem empty (h : Wave H γ P Q R W U) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric H γ) j k x = 0 := by
  fin_cases j
  · exact ricci_time h k x hx
  · exact ricci_space h k x hx
  · exact ricci_angle h k x hx
  · exact ricci_along h k x hx

/-- The second derivatives of the height. -/
noncomputable def heightTT (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * ((root p.1 ρ τ)⁻¹ ^ 3 - 3 * (p.1 + τ * Complex.I) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5).re).sum
noncomputable def heightTR (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * (3 * ρ * ((p.1 + τ * Complex.I) * Complex.I) * (root p.1 ρ τ)⁻¹ ^ 5).re).sum
noncomputable def heightRR (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * (-(root p.1 ρ τ)⁻¹ ^ 3 + 3 * (ρ : ℂ) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5).re).sum

/-- **The pulse is such a wave.** -/
theorem pulse_wave {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : Wave (fun τ ρ => height L ρ τ) (fun τ ρ => gamma L ρ τ) (fun τ ρ => heightT L ρ τ) (fun τ ρ => heightR L ρ τ) (fun τ ρ => heightTT L ρ τ) (fun τ ρ => heightTR L ρ τ) (fun τ ρ => heightRR L ρ τ) where
  first τ ρ _ := ⟨height_time hL ρ τ, height_space hL ρ τ⟩
  time τ ρ _ := by
    refine ⟨list_derives fun p hp => (real_part (time_twice (hL p hp) ρ τ)).const_mul _, list_derives fun p hp => (real_part ?_).const_mul _⟩
    refine ((inv_space (hL p hp) ρ τ 3).const_mul (-((p.1 + τ * Complex.I) * Complex.I))).congr_deriv ?_
    push_cast
    ring
  space τ ρ _ := by
    refine ⟨list_derives fun p hp => (real_part ?_).const_mul _, list_derives fun p hp => (real_part (space_twice (hL p hp) ρ τ)).const_mul _⟩
    refine ((inv_time (hL p hp) ρ τ 3).const_mul (-(ρ : ℂ))).congr_deriv ?_
    push_cast
    ring
  wave τ ρ hρ := by
    rw [heightTT, heightRR, heightR, div_eq_inv_mul, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have r0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have r := root_ne (hL p hp) ρ τ
    have sq := root_sq (ζ := p.1) ρ τ
    have e : (root p.1 ρ τ)⁻¹ ^ 3 - 3 * (p.1 + τ * Complex.I) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5 = (-(root p.1 ρ τ)⁻¹ ^ 3 + 3 * (ρ : ℂ) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5) + ((ρ⁻¹ : ℝ) : ℂ) * (-(ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3) := by
      have w : (p.1 + τ * Complex.I) ^ 2 = root p.1 ρ τ ^ 2 - (ρ : ℂ) ^ 2 := by rw [sq]; ring
      rw [w]
      push_cast
      field_simp
      ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul]
    ring
  rate τ ρ _ := ⟨gamma_time hL ρ τ, gamma_space hL ρ τ⟩

/-- **The spacetime of the pulse solves Einstein's equations.** -/
theorem pulse_empty {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (metric (fun τ ρ => height L ρ τ) (fun τ ρ => gamma L ρ τ)) j k x = 0 := empty (pulse_wave hL) j k x hx

#print axioms part_congr
#print axioms part_two
#print axioms Two.zero
#print axioms metric_two
#print axioms metric_inv
#print axioms symbols
#print axioms table_two
#print axioms ricci_table
#print axioms ricci_time
#print axioms ricci_space
#print axioms ricci_angle
#print axioms ricci_along
#print axioms empty
#print axioms pulse_wave
#print axioms pulse_empty
end Curvature
