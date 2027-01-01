import Least

/- **Determinants of averages on a circle, one row more.** For a weight `w` on the circle take the averages of `e^{i(k-j)θ} w` for `j, k < n` as a matrix. This file proves how its determinant changes with one more row: it gets multiplied by a least value of averages. The least value runs over all polynomials that are one at a given point. -/
namespace Minors
open MeasureTheory Filter Topology Least
open scoped ComplexConjugate Real

/-- The average of `conj f · g` with the weight `w`. -/
noncomputable def meet (w : ℝ → ℝ) (f g : ℂ → ℂ) : ℂ := ∫ θ, conj (f (rim θ)) * g (rim θ) * w θ ∂around

/-- The matrix of the averages of `e^{i(k-j)θ}` with the weight `w`. -/
noncomputable def table (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => meet w (fun z => z ^ (j : ℕ)) (fun z => z ^ (k : ℕ))

/-- Functions that are continuous on the circle. -/
def Mild (f : ℂ → ℂ) : Prop := Continuous fun θ => f (rim θ)

variable {w : ℝ → ℝ} (cw : Continuous w)

theorem Mild.pow (k : ℕ) : Mild fun z => z ^ k := rim_continuous.pow k
theorem Mild.add {f g : ℂ → ℂ} (hf : Mild f) (hg : Mild g) : Mild fun z => f z + g z := Continuous.add hf hg
theorem Mild.mul {f g : ℂ → ℂ} (hf : Mild f) (hg : Mild g) : Mild fun z => f z * g z := Continuous.mul hf hg
theorem Mild.const (c : ℂ) : Mild fun _ => c := continuous_const

include cw in
theorem meet_averaged {f g : ℂ → ℂ} (hf : Mild f) (hg : Mild g) : Integrable (fun θ => conj (f (rim θ)) * g (rim θ) * w θ) around :=
  averaged (((Complex.continuous_conj.comp hf).mul hg).mul (Complex.continuous_ofReal.comp cw))

include cw in
theorem meet_add_right {f g h : ℂ → ℂ} (hf : Mild f) (hg : Mild g) (hh : Mild h) (c : ℂ) : meet w f (fun z => g z + c * h z) = meet w f g + c * meet w f h := by
  rw [meet, meet, meet, ← integral_const_mul, ← integral_add (meet_averaged cw hf hg) ((meet_averaged cw hf hh).const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  ring

theorem meet_conj (f g : ℂ → ℂ) : conj (meet w f g) = meet w g f := by
  rw [meet, meet, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

include cw in
theorem meet_add_left {f g h : ℂ → ℂ} (hf : Mild f) (hg : Mild g) (hh : Mild h) (c : ℂ) : meet w (fun z => g z + c * h z) f = meet w g f + conj c * meet w h f := by
  rw [← meet_conj, meet_add_right cw hf hg hh, map_add, map_mul, meet_conj, meet_conj]

/-- The functions `1, z - α, (z - α) z, (z - α) z², …`. -/
noncomputable def rung (α : ℂ) (k : ℕ) (z : ℂ) : ℂ := Nat.casesOn k 1 fun k => (z - α) * z ^ k

theorem rung_mild (α : ℂ) (k : ℕ) : Mild (rung α k) := by
  rcases k with _ | k
  · exact Mild.const 1
  · exact Continuous.mul (rim_continuous.sub continuous_const) (rim_continuous.pow k)

theorem rung_step (α : ℂ) (k : ℕ) : (fun z : ℂ => z ^ (k + 1)) = fun z => rung α (k + 1) z + α * z ^ k := funext fun z => by
  show z ^ (k + 1) = (z - α) * z ^ k + α * z ^ k
  ring

include cw in
/-- **Both systems of functions have the same determinant.** -/
theorem table_rungs (α : ℂ) (n : ℕ) : (table w (n + 1)).det = (Matrix.of fun j k : Fin (n + 1) => meet w (rung α j) (rung α k)).det := by
  have first : (table w (n + 1)).det = (Matrix.of fun j k : Fin (n + 1) => meet w (rung α j) (fun z => z ^ (k : ℕ))).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => conj α) (fun k => ?_) fun j k => ?_
    · simp only [table, Matrix.of_apply, Fin.val_zero, pow_zero]
      rfl
    · show meet w (fun z => z ^ ((j : ℕ) + 1)) _ = meet w (rung α (j + 1)) _ + conj α * meet w (fun z => z ^ (j : ℕ)) _
      rw [rung_step α j]
      exact meet_add_left cw (Mild.pow _) (rung_mild α _) (Mild.pow _) α
  rw [first]
  refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => α) (fun k => ?_) fun j k => ?_
  · simp only [Matrix.of_apply, Fin.val_zero, pow_zero]
    rfl
  · show meet w (rung α j) (fun z => z ^ ((k : ℕ) + 1)) = meet w (rung α j) (rung α (k + 1)) + α * meet w (rung α j) (fun z => z ^ (k : ℕ))
    rw [rung_step α k]
    exact meet_add_right cw (rung_mild α _) (rung_mild α _) (Mild.pow _) α

/-- A polynomial with `n` coefficients. -/
noncomputable def poly {n : ℕ} (d : Fin n → ℂ) (z : ℂ) : ℂ := ∑ k, d k * z ^ (k : ℕ)

/-- A polynomial that is one at `α`. -/
noncomputable def fixed (α : ℂ) {n : ℕ} (d : Fin n → ℂ) (z : ℂ) : ℂ := 1 + (z - α) * poly d z

theorem poly_mild {n : ℕ} (d : Fin n → ℂ) : Mild (poly d) := continuous_finset_sum _ fun _ _ => continuous_const.mul (rim_continuous.pow _)

theorem fixed_mild (α : ℂ) {n : ℕ} (d : Fin n → ℂ) : Mild (fixed α d) := continuous_const.add ((rim_continuous.sub continuous_const).mul (poly_mild d))

theorem fixed_rungs (α : ℂ) {n : ℕ} (d : Fin n → ℂ) : fixed α d = fun z => ∑ k : Fin (n + 1), (Fin.cons 1 d : Fin (n + 1) → ℂ) k * rung α k z := funext fun z => by
  rw [Fin.sum_univ_succ, fixed, poly, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  refine congrArg₂ _ (by simp [rung]) (Finset.sum_congr rfl fun k _ => ?_)
  show _ = d k * ((z - α) * z ^ (k : ℕ))
  ring

include cw in
theorem meet_sum_right {κ : Type*} [Fintype κ] {f : ℂ → ℂ} (hf : Mild f) {g : κ → ℂ → ℂ} (hg : ∀ k, Mild (g k)) (c : κ → ℂ) : meet w f (fun z => ∑ k, c k * g k z) = ∑ k, c k * meet w f (g k) := by
  simp only [meet, ← integral_const_mul]
  rw [← integral_finset_sum _ fun k _ => (meet_averaged cw hf (hg k)).const_mul (c k)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The weight with the factor `|z - α|²`. -/
noncomputable def tilt (w : ℝ → ℝ) (α : ℂ) (θ : ℝ) : ℝ := w θ * ‖rim θ - α‖ ^ 2

theorem meet_tilt (α : ℂ) (j k : ℕ) : meet w (rung α (j + 1)) (rung α (k + 1)) = meet (tilt w α) (fun z => z ^ j) (fun z => z ^ k) := by
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  show conj ((rim θ - α) * rim θ ^ j) * ((rim θ - α) * rim θ ^ k) * (w θ : ℂ) = conj (rim θ ^ j) * rim θ ^ k * ((w θ * ‖rim θ - α‖ ^ 2 : ℝ) : ℂ)
  have n : (rim θ - α) * conj (rim θ - α) = ((‖rim θ - α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, ← n, map_mul]
  ring

include cw in
/-- **One row more.** The determinant gets multiplied by the average of `|p|²`, for a polynomial `p` that is one at `α` and orthogonal to all polynomials that vanish there. -/
theorem one_more (α : ℂ) (n : ℕ) (h : (table (tilt w α) n).det ≠ 0) :
    ∃ d : Fin n → ℂ, (∀ k : Fin n, meet w (rung α (k + 1)) (fixed α d) = 0) ∧ (table w (n + 1)).det = (table (tilt w α) n).det * meet w (fixed α d) (fixed α d) := by
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun j k => meet w (rung α j) (rung α k)
  let H := table (tilt w α) n
  have HR : R.submatrix Fin.succ Fin.succ = H := Matrix.ext fun j k => meet_tilt α j k
  let b : Fin n → ℂ := fun j => R j.succ 0
  let d : Fin n → ℂ := H⁻¹.mulVec (-b)
  have solve : H.mulVec d = -b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  let c : Fin (n + 1) → ℂ := Fin.cons 1 d
  have row : ∀ j : Fin (n + 1), meet w (rung α j) (fixed α d) = ∑ k, c k * R j k := fun j => by
    rw [fixed_rungs]
    exact meet_sum_right cw (rung_mild α _) (fun k => rung_mild α _) c
  have zero : ∀ j : Fin n, meet w (rung α (j + 1)) (fixed α d) = 0 := fun j => by
    have r := row j.succ
    rw [Fin.sum_univ_succ] at r
    have s := congrFun solve j
    have e : ∑ k : Fin n, c k.succ * R j.succ k.succ = -b j := by
      rw [← Pi.neg_apply, ← s, ← HR]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e] at r
    refine r.trans ?_
    show 1 * R j.succ 0 + -(R j.succ 0) = 0
    ring
  refine ⟨d, zero, ?_⟩
  have own : meet w (fixed α d) (fixed α d) = meet w (rung α 0) (fixed α d) := by
    rw [← meet_conj]
    nth_rw 2 [fixed_rungs]
    rw [meet_sum_right cw (fixed_mild α d) (fun k => rung_mild α _), map_sum, Fin.sum_univ_succ]
    have z : ∀ k : Fin n, conj ((Fin.cons 1 d : Fin (n + 1) → ℂ) k.succ * meet w (fixed α d) (rung α (k.succ : ℕ))) = 0 := fun k => by
      rw [map_mul, meet_conj]
      exact mul_eq_zero_of_right _ (zero k)
    rw [Finset.sum_eq_zero fun k _ => z k, add_zero, map_mul, meet_conj, Fin.cons_zero, map_one, one_mul]
    rfl
  have col := R.det_updateCol_sum 0 c
  rw [show c 0 = 1 from rfl, one_smul] at col
  rw [table_rungs cw α n, own]
  show R.det = _
  rw [← col, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Matrix.updateCol_self]
    simp only [smul_eq_mul, Fin.val_zero, pow_zero, one_mul]
    rw [← row 0]
    have sub : ((R.updateCol 0 fun k => ∑ i, c i * R k i).submatrix (Fin.succAbove 0) Fin.succ) = H := by
      rw [← HR]
      ext j k
      rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero k), Fin.succAbove_zero]
      rfl
    rw [sub, mul_comm]
    rfl
  · intro j _
    rw [Matrix.updateCol_self]
    simp only [smul_eq_mul]
    rw [← row j.succ]
    have := zero j
    rw [show meet w (rung α (j.succ : ℕ)) (fixed α d) = 0 from this]
    ring

include cw in
/-- **The value of this average is the least one**, among all polynomials that are one at `α`. -/
theorem one_least (pos : ∀ θ, 0 ≤ w θ) (α : ℂ) {n : ℕ} {d : Fin n → ℂ} (h : ∀ k : Fin n, meet w (rung α (k + 1)) (fixed α d) = 0) (e : Fin n → ℂ) : (meet w (fixed α d) (fixed α d)).re ≤ (meet w (fixed α e) (fixed α e)).re := by
  let s : ℂ → ℂ := fun z => ∑ k : Fin n, (e k - d k) * rung α (k + 1) z
  have ms : Mild s := continuous_finset_sum _ fun k _ => continuous_const.mul (rung_mild α _)
  have mf := fixed_mild α d
  have q : fixed α e = fun z => fixed α d z + 1 * s z := funext fun z => by
    show 1 + (z - α) * ∑ k, e k * z ^ (k : ℕ) = 1 + (z - α) * ∑ k, d k * z ^ (k : ℕ) + 1 * ∑ k : Fin n, (e k - d k) * ((z - α) * z ^ (k : ℕ))
    rw [one_mul, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have o : meet w (fixed α d) s = 0 := by
    rw [meet_sum_right cw mf fun k => rung_mild α _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← meet_conj, h k, map_zero, mul_zero]
  have o' : meet w s (fixed α d) = 0 := by rw [← meet_conj, o, map_zero]
  have ss : 0 ≤ (meet w s s).re := by
    have i := meet_averaged cw ms ms
    have r := integral_re i
    simp only [RCLike.re_to_complex] at r
    rw [meet, ← r]
    refine integral_nonneg fun θ => ?_
    show 0 ≤ (conj (s (rim θ)) * s (rim θ) * (w θ : ℂ)).re
    rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (pos θ)
  rw [q, meet_add_right cw (mf.add ((Mild.const 1).mul ms)) mf ms, meet_add_left cw mf mf ms, meet_add_left cw ms mf ms, o, o']
  simp only [map_one, one_mul, mul_zero, add_zero, zero_add, Complex.add_re]
  linarith

#print axioms Mild.pow
#print axioms Mild.add
#print axioms Mild.mul
#print axioms Mild.const
#print axioms meet_averaged
#print axioms meet_add_right
#print axioms meet_conj
#print axioms meet_add_left
#print axioms rung_mild
#print axioms rung_step
#print axioms table_rungs
#print axioms poly_mild
#print axioms fixed_mild
#print axioms fixed_rungs
#print axioms meet_sum_right
#print axioms meet_tilt
#print axioms one_more
#print axioms one_least
end Minors
