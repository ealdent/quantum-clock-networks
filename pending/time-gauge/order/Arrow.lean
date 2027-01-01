import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Emerge

/- Two two-level parts coupled by a XX + b YY + c ZZ. Does the constraint
   say which way the readings run, or only which lies between which? -/
namespace Arrow
open Matrix NormedSpace Emerge
open scoped Kronecker Matrix.Norms.Operator

abbrev Two := Fin 2 × Fin 2
abbrev Op := Matrix Two Two ℂ

/-- The antisymmetric form on a two-level part. -/
def eps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The form on the pair. -/
def form : Op := eps ⊗ₖ eps

theorem eps_det (a : Matrix (Fin 2) (Fin 2) ℂ) : aᵀ * eps * a = a.det • eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eps, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem form_local (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    (a ⊗ₖ b)ᵀ * form * (a ⊗ₖ b) = (a.det * b.det) • form := by
  unfold form
  rw [← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, eps_det,
    eps_det, smul_kronecker, kronecker_smul, smul_smul]

/-- A trace that changes only by a number under frames on the parts. -/
noncomputable def tau (U : Op) : ℂ := trace (Uᵀ * form * U * form)

theorem tau_local (a b c d : Matrix (Fin 2) (Fin 2) ℂ) (U : Op) :
    tau ((a ⊗ₖ b) * U * (c ⊗ₖ d)) = a.det * b.det * (c.det * d.det) * tau U := by
  have flip : ∀ c d : Matrix (Fin 2) (Fin 2) ℂ,
      (c ⊗ₖ d) * form * (c ⊗ₖ d)ᵀ = (c.det * d.det) • form := by
    intro c d
    have := form_local cᵀ dᵀ
    rwa [det_transpose, det_transpose, ← kroneckerMap_transpose, transpose_transpose,
      transpose_transpose, kroneckerMap_transpose] at this
  unfold tau
  rw [transpose_mul, transpose_mul]
  calc trace ((c ⊗ₖ d)ᵀ * (Uᵀ * (a ⊗ₖ b)ᵀ) * form * ((a ⊗ₖ b) * U * (c ⊗ₖ d)) * form)
      = trace ((c ⊗ₖ d)ᵀ * (Uᵀ * ((a ⊗ₖ b)ᵀ * form * (a ⊗ₖ b)) * U * ((c ⊗ₖ d) * form))) := by
        simp only [Matrix.mul_assoc]
    _ = trace (Uᵀ * ((a ⊗ₖ b)ᵀ * form * (a ⊗ₖ b)) * U * ((c ⊗ₖ d) * form * (c ⊗ₖ d)ᵀ)) := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [form_local, flip]
        simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
        ring

/-- Makhlin's first invariant, without its constant. -/
noncomputable def makhlin (U : Op) : ℂ := tau U ^ 2 / U.det

theorem makhlin_local (a b c d : Matrix (Fin 2) (Fin 2) ℂ) (U : Op) (ha : a.det ≠ 0)
    (hb : b.det ≠ 0) (hc : c.det ≠ 0) (hd : d.det ≠ 0) :
    makhlin ((a ⊗ₖ b) * U * (c ⊗ₖ d)) = makhlin U := by
  unfold makhlin
  rw [tau_local, det_mul, det_mul, det_kronecker, det_kronecker]
  simp only [Fintype.card_fin]
  by_cases h : U.det = 0
  · simp [h]
  · field_simp

/-- **The sense of a block.** Its imaginary part, with the sign turned. -/
noncomputable def sense (u : unitaryGroup Two ℂ) : ℝ := -(makhlin (u : Op)).im

theorem det_ne {a : Matrix (Fin 2) (Fin 2) ℂ} (h : a ∈ unitaryGroup (Fin 2) ℂ) : a.det ≠ 0 := by
  have := congrArg Matrix.det (mem_unitaryGroup_iff.mp h)
  rw [det_mul, det_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem sense_local (a : unitaryGroup Two ℂ) (ha : a ∈ locals (Fin 2) (Fin 2)) (b : unitaryGroup Two ℂ)
    (hb : b ∈ locals (Fin 2) (Fin 2)) (u : unitaryGroup Two ℂ) : sense (a * u * b) = sense u := by
  obtain ⟨a1, h1, a2, h2, ea⟩ := ha
  obtain ⟨b1, k1, b2, k2, eb⟩ := hb
  unfold sense
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ea, eb,
    makhlin_local _ _ _ _ _ (det_ne h1) (det_ne h2) (det_ne k1) (det_ne k2)]

/-! ## The coupling -/

def px : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def py : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The coupling a XX + b YY + c ZZ. -/
noncomputable def coupling (a b c : ℝ) : Op :=
  (a : ℂ) • (px ⊗ₖ px) + (b : ℂ) • (py ⊗ₖ py) + (c : ℂ) • (pz ⊗ₖ pz)

theorem coupling_hermitian (a b c : ℝ) : (coupling a b c).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [coupling, px, py, pz, Matrix.conjTranspose_apply]

/-- Four vectors that every such coupling keeps, as columns. -/
def bell : Op := Matrix.of fun x y =>
  (![![![![1, 0], ![0, Complex.I]], ![![0, Complex.I], ![1, 0]]],
     ![![![0, Complex.I], ![-1, 0]], ![![1, 0], ![0, -Complex.I]]]] :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) x.1 x.2 y.1 y.2

/-- Its inverse. -/
noncomputable def bellInv : Op := Matrix.of fun x y => 1/2 * star (bell y x)

/-- The four energies. -/
def energy (a b c : ℝ) : Two → ℝ := fun x =>
  (![![a - b + c, a + b - c], ![-a - b - c, -a + b + c]] : Fin 2 → Fin 2 → ℝ) x.1 x.2

theorem bell_inv : bell * bellInv = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bell, bellInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem inv_bell : bellInv * bell = 1 := mul_eq_one_comm.mp bell_inv

theorem bell_form : bellᵀ * form * bell = (2 : ℂ) • 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bell, form, eps, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem inv_form : bellInv * form * bellInvᵀ = (1/2 : ℂ) • 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bell, bellInv, form, eps, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem coupling_bell (a b c : ℝ) :
    coupling a b c * bell = bell * diagonal (fun x => (energy a b c x : ℂ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [coupling, bell, energy, px, py, pz, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal] <;> ring_nf

/-- The phases of the four vectors a time t apart. -/
noncomputable def phase (a b c t : ℝ) : Two → ℂ :=
  fun x => Complex.exp (-(t * energy a b c x : ℝ) * Complex.I)

theorem turn_bell (a b c t : ℝ) :
    turn (coupling a b c) t = bell * diagonal (phase a b c t) * bellInv := by
  let u : Opˣ := ⟨bell, bellInv, bell_inv, inv_bell⟩
  have e : t • ((-Complex.I) • coupling a b c) =
      u * diagonal (fun x => -(t * energy a b c x : ℝ) * Complex.I) * (↑u⁻¹ : Op) := by
    show _ = bell * _ * bellInv
    have : coupling a b c = bell * diagonal (fun x => (energy a b c x : ℂ)) * bellInv := by
      rw [← coupling_bell, Matrix.mul_assoc, bell_inv, Matrix.mul_one]
    have d : diagonal (fun x => -((t * energy a b c x : ℝ) : ℂ) * Complex.I) =
        t • ((-Complex.I) • diagonal (fun x => (energy a b c x : ℂ))) := by
      ext x y
      by_cases h : x = y
      · subst h; simp; ring
      · simp [h]
    rw [this, d]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have dc : Continuous (diagonalRingHom Two ℂ) :=
    LinearMap.continuous_of_finiteDimensional (diagonalLinearMap Two ℝ ℂ)
  unfold turn
  rw [e, exp_units_conj]
  show bell * _ * bellInv = _
  congr 2
  have := map_exp ℝ (diagonalRingHom Two ℂ) dc (fun x => -(t * energy a b c x : ℝ) * Complex.I)
  rw [show diagonal (fun x => -((t * energy a b c x : ℝ) : ℂ) * Complex.I) =
    diagonalRingHom Two ℂ (fun x => -((t * energy a b c x : ℝ) : ℂ) * Complex.I) from rfl, ← this]
  show diagonal _ = _
  congr 1
  funext x
  rw [Pi.coe_exp, phase, Complex.exp_eq_exp_ℂ, exp_eq_exp ℝ ℂ]

theorem tau_turn (a b c t : ℝ) :
    tau (turn (coupling a b c) t) = ∑ x, phase a b c t x ^ 2 := by
  rw [turn_bell]
  set D := diagonal (phase a b c t) with hD
  have dt : Dᵀ = D := diagonal_transpose _
  unfold tau
  rw [transpose_mul, transpose_mul, dt]
  calc trace (bellInvᵀ * (D * bellᵀ) * form * (bell * D * bellInv) * form)
      = trace (bellInvᵀ * (D * (bellᵀ * form * bell) * D * (bellInv * form))) := by
        simp only [Matrix.mul_assoc]
    _ = trace (D * (bellᵀ * form * bell) * D * (bellInv * form * bellInvᵀ)) := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = trace (D * D) := by
        rw [bell_form, inv_form]
        simp [smul_smul]
    _ = _ := by
        rw [hD, diagonal_mul_diagonal, trace_diagonal]
        exact Finset.sum_congr rfl fun x _ => (sq _).symm

theorem det_turn (a b c t : ℝ) : (turn (coupling a b c) t).det = 1 := by
  rw [turn_bell, det_mul, det_mul, mul_right_comm, ← det_mul, bell_inv, det_one, one_mul,
    det_diagonal]
  simp only [phase, ← Complex.exp_sum, ← Finset.sum_mul]
  have : ∑ x, -((t * energy a b c x : ℝ) : ℂ) = 0 := by
    simp [energy, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  rw [this, zero_mul, Complex.exp_zero]

/-- **The sense of a block is a product of three sines**, one for each
    strength of the coupling. -/
theorem sense_law (a b c t : ℝ) : sense (law (coupling_hermitian a b c) t) =
    4 * Real.sin (4 * a * t) * Real.sin (4 * b * t) * Real.sin (4 * c * t) := by
  have ph : ∀ s : ℝ, Complex.exp (-(s : ℂ) * Complex.I) ^ 2 =
      (Real.cos (2 * s) : ℂ) - Real.sin (2 * s) * Complex.I := by
    intro s
    rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (-(s : ℂ) * Complex.I) = ((-(2 * s) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  set A := 2 * (a * t) with hA
  set B := 2 * (b * t) with hB
  set C := 2 * (c * t) with hC
  have total : tau (turn (coupling a b c) t) =
      ((4 * (Real.cos A * Real.cos B * Real.cos C) : ℝ) : ℂ) -
        ((4 * (Real.sin A * Real.sin B * Real.sin C) : ℝ) : ℂ) * Complex.I := by
    rw [tau_turn]
    simp only [phase, ph, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum]
    have e1 : 2 * (t * (a - b + c)) = A - B + C := by rw [hA, hB, hC]; ring
    have e2 : 2 * (t * (a + b - c)) = A + B - C := by rw [hA, hB, hC]; ring
    have e3 : 2 * (t * (-a - b - c)) = -(A + B + C) := by rw [hA, hB, hC]; ring
    have e4 : 2 * (t * (-a + b + c)) = -A + B + C := by rw [hA, hB, hC]; ring
    have cs : ∑ x, Real.cos (2 * (t * energy a b c x)) =
        4 * (Real.cos A * Real.cos B * Real.cos C) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, energy, Matrix.cons_val_zero,
        Matrix.cons_val_one, e1, e2, e3, e4, Real.cos_neg]
      simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]
      ring
    have sn : ∑ x, Real.sin (2 * (t * energy a b c x)) =
        4 * (Real.sin A * Real.sin B * Real.sin C) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, energy, Matrix.cons_val_zero,
        Matrix.cons_val_one, e1, e2, e3, e4, Real.sin_neg]
      simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]
      ring
    rw [cs, sn]
  have d1 : Real.sin (4 * a * t) = 2 * Real.sin A * Real.cos A := by
    rw [← Real.sin_two_mul]; congr 1; rw [hA]; ring
  have d2 : Real.sin (4 * b * t) = 2 * Real.sin B * Real.cos B := by
    rw [← Real.sin_two_mul]; congr 1; rw [hB]; ring
  have d3 : Real.sin (4 * c * t) = 2 * Real.sin C * Real.cos C := by
    rw [← Real.sin_two_mul]; congr 1; rw [hC]; ring
  show -(tau (turn (coupling a b c) t) ^ 2 / (turn (coupling a b c) t).det).im = _
  rw [det_turn, div_one, total, d1, d2, d3, sq, Complex.mul_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **A rule for the direction.** Reading k comes after reading l when the
    block between them has positive sense. -/
noncomputable def after (K : Type*) : Order.Rule (locals (Fin 2) (Fin 2)) K where
  rel V l k := 0 < sense (V k * (V l)⁻¹)
  frame := by
    rintro V V' ⟨g, hg, w, e⟩
    funext l k
    have : V' k * (V' l)⁻¹ = g k * (V k * (V l)⁻¹) * (g l)⁻¹ := by rw [e, e]; group
    rw [this, sense_local _ (hg k) _ ((locals (Fin 2) (Fin 2)).inv_mem (hg l))]
  rename := fun _ _ _ _ => Iff.rfl

/-- **Three strengths, none zero: the constraint gives the direction.** If
    their product is positive, one rule reads the order of the readings
    together with its sense, for all separations below a fixed range. -/
theorem direction {a b c : ℝ} (pos : 0 < a * b * c) {K : Type*} (t : K → ℝ)
    (ra : ∀ l k, |4 * a * (t k - t l)| < Real.pi) (rb : ∀ l k, |4 * b * (t k - t l)| < Real.pi)
    (rc : ∀ l k, |4 * c * (t k - t l)| < Real.pi) (l k : K) :
    (after K).rel (fun k => law (coupling_hermitian a b c) (t k)) l k ↔ t l < t k := by
  show 0 < sense _ ↔ _
  rw [law_block, sense_law]
  -- the sine of x times s has the sign of x times s
  have sgn : ∀ x : ℝ, |4 * x * (t k - t l)| < Real.pi →
      ∃ p > 0, x ≠ 0 → t k ≠ t l → Real.sin (4 * x * (t k - t l)) = p * (x * (t k - t l)) := by
    intro x hx
    by_cases z : 4 * x * (t k - t l) = 0
    · refine ⟨1, one_pos, fun nx nt => absurd z ?_⟩
      exact mul_ne_zero (mul_ne_zero four_ne_zero nx) (sub_ne_zero.mpr nt)
    · refine ⟨Real.sin (4 * x * (t k - t l)) / (x * (t k - t l)), ?_, fun nx nt => ?_⟩
      · rcases lt_or_gt_of_ne z with neg | ps
        · exact div_pos_of_neg_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt neg (abs_lt.mp hx).1) (by linarith)
        · exact div_pos (Real.sin_pos_of_pos_of_lt_pi ps (abs_lt.mp hx).2) (by linarith)
      · rw [div_mul_cancel₀ _ (mul_ne_zero nx (sub_ne_zero.mpr nt))]
  have na : a ≠ 0 := by rintro rfl; simp at pos
  have nb : b ≠ 0 := by rintro rfl; simp at pos
  have nc : c ≠ 0 := by rintro rfl; simp at pos
  by_cases same : t k = t l
  · simp [same]
  obtain ⟨p, hp, ep⟩ := sgn a (ra l k)
  obtain ⟨q, hq, eq⟩ := sgn b (rb l k)
  obtain ⟨r, hr, er⟩ := sgn c (rc l k)
  rw [ep na same, eq nb same, er nc same]
  have : 4 * (p * (a * (t k - t l))) * (q * (b * (t k - t l))) * (r * (c * (t k - t l))) =
      4 * p * q * r * (a * b * c) * (t k - t l) ^ 3 := by ring
  rw [this, mul_pos_iff_of_pos_left (by positivity), Odd.pow_pos_iff (by decide), sub_pos]

private theorem past (p q : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ) (h : p * q = r • (q * p)) :
    (p ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (q ⊗ₖ q) = r • ((q ⊗ₖ q) * (p ⊗ₖ 1)) := by
  rw [← Matrix.mul_kronecker_mul, h, smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

private theorem swaps :
    (px * py = (-1 : ℂ) • (py * px) ∧ px * pz = (-1 : ℂ) • (pz * px)) ∧
    (py * px = (-1 : ℂ) • (px * py) ∧ py * pz = (-1 : ℂ) • (pz * py)) ∧
    (pz * px = (-1 : ℂ) • (px * pz) ∧ pz * py = (-1 : ℂ) • (py * pz)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [px, py, pz, Matrix.mul_apply, Fin.sum_univ_two]

private theorem squares : px ∈ unitaryGroup (Fin 2) ℂ ∧ py ∈ unitaryGroup (Fin 2) ℂ ∧
    pz ∈ unitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_unitaryGroup_iff] <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [px, py, pz, Matrix.mul_apply, Fin.sum_univ_two]

/-- If one strength is zero, a frame on the first part alone turns the
    coupling into its negative. -/
theorem turned {a b c : ℝ} (zero : a * b * c = 0) : ∃ f ∈ unitaryGroup (Fin 2) ℂ,
    (f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * coupling a b c = -coupling a b c * (f ⊗ₖ 1) := by
  obtain ⟨⟨xy, xz⟩, ⟨yx, yz⟩, zx, zy⟩ := swaps
  rcases mul_eq_zero.mp zero with ab | rfl
  · rcases mul_eq_zero.mp ab with rfl | rfl
    · refine ⟨px, squares.1, ?_⟩
      simp only [coupling, Complex.ofReal_zero, zero_smul, zero_add, Matrix.mul_add, Matrix.mul_smul,
        past _ _ _ xy, past _ _ _ xz, neg_add, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
        neg_smul, one_smul, smul_neg]
    · refine ⟨py, squares.2.1, ?_⟩
      simp only [coupling, Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul,
        past _ _ _ yx, past _ _ _ yz, neg_add, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
        neg_smul, one_smul, smul_neg]
  · refine ⟨pz, squares.2.2, ?_⟩
    simp only [coupling, Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul,
      past _ _ _ zx, past _ _ _ zy, neg_add, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
      neg_smul, one_smul, smul_neg]

/-- **One strength zero: no rule gives a direction.** If the dial looks the
    same from both ends, turning it round gives back the same world. -/
theorem mirror {a b c : ℝ} (zero : a * b * c = 0) {K : Type*} (t : K → ℝ) (σ : Equiv.Perm K)
    (e : ℝ) (even : ∀ k, t (σ k) = e - t k) :
    Order.Symmetry (locals (Fin 2) (Fin 2)) (fun k => law (coupling_hermitian a b c) (t k)) σ := by
  obtain ⟨f, hf, turns⟩ := turned zero
  set h := coupling_hermitian a b c
  have ff : f * star f = 1 := mem_unitaryGroup_iff.mp hf
  have ff' : star f * f = 1 := mem_unitaryGroup_iff'.mp hf
  let F : unitaryGroup Two ℂ := ⟨f ⊗ₖ 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← star_eq_conjTranspose, ff]
    simp⟩
  have memF : F ∈ locals (Fin 2) (Fin 2) := ⟨f, hf, 1, one_mem _, rfl⟩
  have rev : ∀ s, law h (-s) = F * law h s * F⁻¹ := by
    intro s
    apply Subtype.ext
    show turn (coupling a b c) (-s) = (f ⊗ₖ 1) * turn (coupling a b c) s * star (f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let u : Opˣ := ⟨F, star (F : Op), mem_unitaryGroup_iff.mp F.2, mem_unitaryGroup_iff'.mp F.2⟩
    have := exp_units_conj ℝ u (s • ((-Complex.I) • coupling a b c))
    unfold turn
    refine Eq.trans ?_ this
    congr 1
    show _ = (f ⊗ₖ 1) * (s • ((-Complex.I) • coupling a b c)) * star (f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [Matrix.mul_smul, Matrix.mul_smul, turns, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      show (f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star (f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 from
        mem_unitaryGroup_iff.mp F.2, Matrix.mul_one, smul_neg, smul_neg, neg_smul]
  have add : ∀ s r, law h (s + r) = law h s * law h r := fun s r => Subtype.ext (turn_add _ s r)
  refine ⟨fun _ => F, fun _ => memF, F⁻¹ * law h e, fun k => ?_⟩
  show law h (t (σ k)) = _
  rw [even, sub_eq_neg_add, add, rev]
  group

/-- **The exact condition for a direction.** On a dial of evenly spaced
    readings, with ticks short enough, some rule gives the order together
    with its direction exactly when all three strengths are nonzero. -/
theorem direction_iff (a b c : ℝ) (n : ℕ) {τ : ℝ} (tick : 0 < τ)
    (ra : 4 * |a| * ((n + 2) * τ) < Real.pi) (rb : 4 * |b| * ((n + 2) * τ) < Real.pi)
    (rc : 4 * |c| * ((n + 2) * τ) < Real.pi) :
    (∃ R : Order.Rule (locals (Fin 2) (Fin 2)) (Fin (n + 2)), ∀ l k,
      R.rel (fun k => law (coupling_hermitian a b c) (k.val * τ)) l k ↔ l < k) ↔
      a * b * c ≠ 0 := by
  constructor
  · rintro ⟨R, order⟩ zero
    have s := mirror zero (fun k : Fin (n + 2) => (k.val : ℝ) * τ) Fin.revPerm ((n + 1) * τ)
      (fun k => by
        have : ((Fin.revPerm k).val : ℝ) = (n + 1 : ℝ) - k.val := by
          have h : (Fin.revPerm k).val + k.val = n + 1 := by
            simp only [Fin.revPerm_apply, Fin.val_rev]; omega
          have := congrArg (Nat.cast : ℕ → ℝ) h
          push_cast at this
          linarith
        show ((Fin.revPerm k).val : ℝ) * τ = _
        rw [this]; ring)
    have flip := R.fixed s 0 (Fin.last (n + 1))
    rw [order, order] at flip
    have yes := flip.mpr (Fin.last_pos)
    simp at yes
  · intro ne
    have small : ∀ x : ℝ, 4 * |x| * ((n + 2) * τ) < Real.pi → ∀ l k : Fin (n + 2),
        |4 * x * (k.val * τ - l.val * τ)| < Real.pi := by
      intro x hx l k
      have le : |(k.val * τ - l.val * τ : ℝ)| ≤ (n + 2) * τ := by
        have hk : (k.val : ℝ) ≤ n + 2 := by exact_mod_cast k.is_lt.le
        have hl : (l.val : ℝ) ≤ n + 2 := by exact_mod_cast l.is_lt.le
        have k0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
        have l0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
        rw [← sub_mul, abs_mul, abs_of_pos tick]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) tick.le
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity)) hx
    have lt : ∀ l k : Fin (n + 2), ((l.val : ℝ) * τ < k.val * τ) ↔ l < k := by
      intro l k
      rw [mul_lt_mul_iff_left₀ tick, Nat.cast_lt, Fin.lt_def]
    rcases lt_or_gt_of_ne ne with neg | pos
    · -- the opposite rule
      let back : Order.Rule (locals (Fin 2) (Fin 2)) (Fin (n + 2)) :=
        { rel := fun V l k => 0 < -sense (V k * (V l)⁻¹)
          frame := by
            rintro V V' ⟨g, hg, w, e⟩
            funext l k
            have : V' k * (V' l)⁻¹ = g k * (V k * (V l)⁻¹) * (g l)⁻¹ := by rw [e, e]; group
            rw [this, sense_local _ (hg k) _ ((locals (Fin 2) (Fin 2)).inv_mem (hg l))]
          rename := fun _ _ _ _ => Iff.rfl }
      refine ⟨back, fun l k => ?_⟩
      have d := direction (a := -a) (b := b) (c := c) (by linarith) (fun k : Fin (n+2) => (k.val : ℝ) * τ)
        (small (-a) (by rwa [abs_neg])) (small b rb) (small c rc) l k
      rw [← lt, ← d]
      show 0 < -sense _ ↔ 0 < sense _
      rw [law_block, law_block, sense_law, sense_law]
      have : 4 * -a * (k.val * τ - l.val * τ) = -(4 * a * (k.val * τ - l.val * τ)) := by ring
      rw [this, Real.sin_neg]
      constructor <;> intro h <;> linarith
    · refine ⟨after _, fun l k => ?_⟩
      rw [direction pos (fun k : Fin (n+2) => (k.val : ℝ) * τ) (small a ra) (small b rb) (small c rc) l k, lt]

#print axioms eps_det
#print axioms form_local
#print axioms tau_local
#print axioms makhlin_local
#print axioms sense_local
#print axioms coupling_hermitian
#print axioms turn_bell
#print axioms tau_turn
#print axioms det_turn
#print axioms sense_law
#print axioms direction
#print axioms turned
#print axioms mirror
#print axioms direction_iff
end Arrow
