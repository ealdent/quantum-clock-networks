import Bothways
import Tempo

/- **The determinants for the state with both polarizations.** The averages of its metric on the axis, each multiplied by a power of `e^{iθ}`, form a matrix with two blocks. In the circular directions both blocks belong to one weight, and the part between them has two simple poles. So the theorems in `Bothways` apply. The limit of the determinants is `e^{2γ}`, with the function `γ` in `Tempo` that obeys Einstein's equations. -/
namespace Lumped
open MeasureTheory Filter Topology Least Minors Pointed Szego Rising Leftover Halved Twofold Bothways Offaxis Determinants
open Whirl (eye eye_small eye_ne eye_pos eye_size eye_parts eye_circle eye_far mold mold_shape)
open Twisted (far force shape)
open Parted (back forth back_forth)
open Surds (wide wide_eye)
open Tempo (tempo)
open Matrix (fromBlocks)
open scoped ComplexConjugate Real InnerProductSpace

section lump
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Four blocks as one matrix. -/
def lump (F : Bool → Bool → Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks (F false false) (F false true) (F true false) (F true true)

omit [DecidableEq n] in
theorem lump_mul (F G : Bool → Bool → Matrix n n ℂ) : lump F * lump G = lump fun x y => ∑ p, F x p * G p y := by
  rw [lump, lump, lump, Matrix.fromBlocks_multiply]
  simp only [Fintype.sum_bool, add_comm]

/-- **A change of the directions does not change the determinant.** -/
theorem det_lump (F : Bool → Bool → Matrix n n ℂ) : (lump fun x y => ∑ p, ∑ q, (back x p * forth q y) • F p q).det = (lump F).det := by
  let A : Bool → Bool → Matrix n n ℂ := fun x p => back x p • 1
  let B : Bool → Bool → Matrix n n ℂ := fun x p => forth x p • 1
  have e : (lump fun x y => ∑ p, ∑ q, (back x p * forth q y) • F p q) = lump A * lump F * lump B := by
    rw [lump_mul, lump_mul]
    congr 1
    funext x y
    simp only [A, B, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  have o : lump A * lump B = 1 := by
    rw [lump_mul, lump]
    have h : ∀ x y, ∑ p, A x p * B p y = (if x = y then 1 else 0 : ℂ) • (1 : Matrix n n ℂ) := fun x y => by
      simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      have := congrFun (congrFun back_forth x) y
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    simp only [h]
    simp
  have d := congrArg Matrix.det o
  rw [Matrix.det_mul, Matrix.det_one] at d
  rw [e, Matrix.det_mul, Matrix.det_mul]
  linear_combination (lump F).det * d
end lump

/-- One block of averages. -/
noncomputable def block (m : ℝ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k => ∫ θ, conj (rim θ ^ (j : ℕ)) * rim θ ^ (k : ℕ) * m θ ∂around

/-- The matrix of `Determinants` has four blocks. -/
theorem classical_lump (m : Bool → Bool → ℝ → ℂ) (N : ℕ) (ρ τ : ℝ) : classical m (mode N) (ρ, τ) = (lump fun x y => block (fun θ => m x y (τ + ρ * Real.cos θ)) N).det := by
  have e : (Matrix.of fun i j => against m (mode N i j) ρ τ) = (lump fun x y => block (fun θ => m x y (τ + ρ * Real.cos θ)) N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, against, mode]
    generalize finSumFinEquiv.symm i = i
    generalize finSumFinEquiv.symm j = j
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases i with i | i <;> rcases j with j | j <;> simp [lump, block, Determinants.step]
  show (Matrix.of fun i j => against m (mode N i j) ρ τ).det = _
  rw [e, Matrix.det_submatrix_equiv_self]

section state
variable {α ν ρ : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)

/-- The series that belongs to an event. -/
noncomputable def arc (α ν ρ τ : ℝ) : ℕ → ℂ := bow (eye α ρ τ) (eye (α + 2 * ν) ρ τ)

/-- The number in front of the poles. -/
noncomputable def lead (α ν ρ τ : ℝ) : ℂ := 2 * eye (α + 2 * ν) ρ τ * force α ν * Complex.I / ρ

noncomputable def ratio (α ν ρ τ : ℝ) : ℝ := ‖eye α ρ τ‖ / ‖eye (α + 2 * ν) ρ τ‖

include α0 ν0

theorem later : 0 < α + 2 * ν := by positivity

theorem arc_near : Near (arc α ν ρ τ) := bow_near (eye_small α0 τ) (eye_small (later α0 ν0) τ)

include ρ0

theorem ratio_pos : 0 < ratio α ν ρ τ := div_pos (eye_pos α0 ρ0 τ) (eye_pos (later α0 ν0) ρ0 τ)

/-- The weight in the circular directions. -/
theorem arc_load (θ : ℝ) : far (α + 2 * ν) (τ + ρ * Real.cos θ) / far α (τ + ρ * Real.cos θ) = ratio α ν ρ τ * load (arc α ν ρ τ) θ := by
  have b0 := later α0 ν0
  have a1 := eye_far ρ0 τ α0 θ
  have a2 := eye_far ρ0 τ b0 θ
  have a3 := bow_norm (eye_small (ρ := ρ) α0 τ) (eye_small (ρ := ρ) b0 τ) (rim_norm θ).le
  have f1 := Twisted.far_pos α0 (τ + ρ * Real.cos θ)
  have s1 := eye_pos α0 ρ0 τ
  have s2 := eye_pos b0 ρ0 τ
  rw [ratio, load, arc, div_eq_iff f1.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff s2.ne']
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  linear_combination a2 - ‖lift (bow (eye α ρ τ) (eye (α + 2 * ν) ρ τ)) (rim θ)‖ ^ 2 * a1 - ρ * a3

/-- The poles are the zeros of the complex time. -/
theorem pole_value (θ : ℝ) : pole (lead α ν ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ) * (((α + 2 * ν : ℝ) : ℂ) + (τ + ρ * Real.cos θ : ℝ) * Complex.I) = force α ν := by
  have b0 := later α0 ν0
  have c := eye_circle (ρ := ρ) b0 τ θ
  have hb := eye_small (ρ := ρ) b0 τ
  have u := rim_conj θ
  have n0 := eye_ne b0 ρ0 τ
  have r0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ0.ne'
  have n1 := rim_apart hb θ
  have n2 : 1 - eye (α + 2 * ν) ρ τ * rim θ ≠ 0 := by simpa using probe_rim (b := conj (eye (α + 2 * ν) ρ τ)) (by rwa [RCLike.norm_conj]) θ
  have c' : 2 * eye (α + 2 * ν) ρ τ * (((α + 2 * ν : ℝ) : ℂ) + (τ + ρ * Real.cos θ : ℝ) * Complex.I) * rim θ = -(Complex.I * ρ) * ((1 - eye (α + 2 * ν) ρ τ * rim θ) * (rim θ - eye (α + 2 * ν) ρ τ)) := by
    linear_combination rim θ * c + Complex.I * ρ * (1 - eye (α + 2 * ν) ρ τ * rim θ) * eye (α + 2 * ν) ρ τ * u
  generalize ((α + 2 * ν : ℝ) : ℂ) + (τ + ρ * Real.cos θ : ℝ) * Complex.I = T at *
  have i := Complex.I_sq
  rw [pole, lead]
  field_simp
  linear_combination (force α ν * Complex.I) * c' - (force α ν * ρ * ((1 - eye (α + 2 * ν) ρ τ * rim θ) * (rim θ - eye (α + 2 * ν) ρ τ))) * i

/-- The metric on the axis in the circular directions, with the weight and the poles. -/
theorem mold_parts (θ : ℝ) : let w := (ratio α ν ρ τ : ℂ) * load (arc α ν ρ τ) θ; let p := pole (lead α ν ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)
    mold α ν (τ + ρ * Real.cos θ) false false = w ∧ mold α ν (τ + ρ * Real.cos θ) true true = w ∧ mold α ν (τ + ρ * Real.cos θ) false true = w * p ∧ mold α ν (τ + ρ * Real.cos θ) true false = w * conj p := by
  intro w p
  have b0 := later α0 ν0
  have l := arc_load α0 ν0 ρ0 τ θ
  have v := pole_value α0 ν0 ρ0 τ θ
  set t := τ + ρ * Real.cos θ
  have f1 := Twisted.far_pos α0 t
  have f2 := Twisted.far_pos b0 t
  have sq : far (α + 2 * ν) t ^ 2 = (α + 2 * ν) ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have sq' : ((far (α + 2 * ν) t : ℝ) : ℂ) ^ 2 = ((α : ℂ) + 2 * ν) ^ 2 + (t : ℂ) ^ 2 := by exact_mod_cast sq
  have wl : w = ((far (α + 2 * ν) t / far α t : ℝ) : ℂ) := by rw [l]; push_cast; rfl
  have c1 : ((far α t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr f1.ne'
  have c2 : ((far (α + 2 * ν) t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr f2.ne'
  have i := Complex.I_sq
  have v1 : p * (((α : ℂ) + 2 * ν) + t * Complex.I) = force α ν := by push_cast at v ⊢; exact v
  have v2 : conj p * (((α : ℂ) + 2 * ν) - t * Complex.I) = force α ν := by
    have := congrArg conj v1
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat] at this
    rw [← this]
    ring
  have q1 : force α ν * (((α : ℂ) + 2 * ν) - t * Complex.I) = p * (far (α + 2 * ν) t : ℂ) ^ 2 := by
    rw [sq', ← v1]
    linear_combination -(p * (t : ℂ) ^ 2) * i
  have q2 : force α ν * (((α : ℂ) + 2 * ν) + t * Complex.I) = conj p * (far (α + 2 * ν) t : ℂ) ^ 2 := by
    rw [sq', ← v2]
    linear_combination -(conj p * (t : ℂ) ^ 2) * i
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mold]
    rw [wl, ← sq']
    push_cast
    field_simp
  · simp only [mold]
    rw [wl, ← sq']
    push_cast
    field_simp
  · simp only [mold]
    rw [wl, q1]
    push_cast
    field_simp
  · simp only [mold]
    rw [wl, q2]
    push_cast
    field_simp

/-- The condition of `Bothways`. -/
theorem arc_unit (θ : ℝ) : ‖lift (arc α ν ρ τ) (rim θ)‖ ^ 4 * (1 - ‖pole (lead α ν ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)‖ ^ 2) = (ratio α ν ρ τ)⁻¹ ^ 2 := by
  have b0 := later α0 ν0
  have l := arc_load α0 ν0 ρ0 τ θ
  have v := congrArg norm (pole_value α0 ν0 ρ0 τ θ)
  have k0 := ratio_pos α0 ν0 ρ0 τ
  set t := τ + ρ * Real.cos θ
  have f1 := Twisted.far_pos α0 t
  have f2 := Twisted.far_pos b0 t
  have sq : far (α + 2 * ν) t ^ 2 = (α + 2 * ν) ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have sq' : far α t ^ 2 = α ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have fs := Twisted.force_sq α0 ν0
  have fn : ‖((α + 2 * ν : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = far (α + 2 * ν) t := by
    rw [far, Complex.norm_add_mul_I]
  rw [norm_mul, fn, Complex.norm_real, Real.norm_of_nonneg (Twisted.force_pos α0 ν0).le] at v
  have p : ‖pole (lead α ν ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)‖ ^ 2 = ((α + 2 * ν) ^ 2 - α ^ 2) / far (α + 2 * ν) t ^ 2 := by
    rw [eq_div_iff (by positivity), ← mul_pow, v, fs]
  have h : ‖lift (arc α ν ρ τ) (rim θ)‖ ^ 2 = far (α + 2 * ν) t / far α t * (ratio α ν ρ τ)⁻¹ := by
    rw [l, load]
    field_simp
  rw [show ‖lift (arc α ν ρ τ) (rim θ)‖ ^ 4 = (‖lift (arc α ν ρ τ) (rim θ)‖ ^ 2) ^ 2 by ring, h, p]
  have : 1 - ((α + 2 * ν) ^ 2 - α ^ 2) / far (α + 2 * ν) t ^ 2 = far α t ^ 2 / far (α + 2 * ν) t ^ 2 := by
    rw [sq', sq]
    field_simp
    ring
  rw [this]
  field_simp

omit ρ0 in
theorem mold_continuous (p q : Bool) : Continuous fun θ => mold α ν (τ + ρ * Real.cos θ) p q := by
  have b0 := later α0 ν0
  have c : ∀ {A : ℝ}, Continuous fun θ : ℝ => far A (τ + ρ * Real.cos θ) := by
    intro A
    unfold far
    fun_prop
  have d : Continuous fun θ : ℝ => ((far α (τ + ρ * Real.cos θ) * far (α + 2 * ν) (τ + ρ * Real.cos θ) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (c.mul c)
  have t : Continuous fun θ : ℝ => ((τ + ρ * Real.cos θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
  have n : ∀ θ, ((far α (τ + ρ * Real.cos θ) * far (α + 2 * ν) (τ + ρ * Real.cos θ) : ℝ) : ℂ) ≠ 0 := fun θ => Complex.ofReal_ne_zero.mpr (mul_pos (Twisted.far_pos α0 _) (Twisted.far_pos b0 _)).ne'
  cases p <;> cases q <;> simp only [mold]
  · exact (continuous_const.add (t.pow 2)).div d n
  · exact (continuous_const.mul (continuous_const.sub (t.mul continuous_const))).div d n
  · exact (continuous_const.mul (continuous_const.add (t.mul continuous_const))).div d n
  · exact (continuous_const.add (t.pow 2)).div d n

/-- **The determinants of the averages of the metric**, for every number of rows. -/
noncomputable def small (n : ℕ) : ℂ :=
  let β := (arc_near (ρ := ρ) α0 ν0 τ).fast
  let hb := eye_small (ρ := ρ) (later α0 ν0) τ
  (1 + ((‖lead α ν ρ τ‖ ^ 2 / (ratio α ν ρ τ)⁻¹ ^ 2 : ℝ) : ℂ) • (leftover β hb n * reached β hb n)).det

omit α0 ν0 ρ0 in
theorem arc_real (k : ℕ) : conj (arc α ν ρ τ k) = arc α ν ρ τ k := bow_real _ _ k

theorem classical_turned (n : ℕ) : classical (fun a b t => (shape α ν a b t : ℂ)) (mode (n + 1)) (ρ, τ) = ((size (arc α ν ρ τ) (n + 1) * size (-arc α ν ρ τ) (n + 1) : ℝ) : ℂ) * small α0 ν0 (ρ := ρ) τ n := by
  have fβ := (arc_near (ρ := ρ) α0 ν0 τ).fast
  have hb := eye_small (ρ := ρ) (later α0 ν0) τ
  have k0 := ratio_pos α0 ν0 ρ0 τ
  have kc : (ratio α ν ρ τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr k0.ne'
  let d := lead α ν ρ τ
  let F : Bool → Bool → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun p q => block (fun θ => mold α ν (τ + ρ * Real.cos θ) p q) (n + 1)
  let G : Bool → Bool → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun p q => match p, q with
    | false, false => gram (rows fβ n) (rows fβ n)
    | false, true => gram (rows fβ n) (others fβ hb d n)
    | true, false => gram (others fβ hb d n) (rows fβ n)
    | true, true => gram (rows fβ n) (rows fβ n)
  have lo : ∀ θ, ((load (arc α ν ρ τ) θ : ℝ) : ℂ) = lift (arc α ν ρ τ) (rim θ) * conj (lift (arc α ν ρ τ) (rim θ)) := fun θ => by rw [load, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have parts := mold_parts α0 ν0 ρ0 τ
  have FG : F = fun p q => (ratio α ν ρ τ : ℂ) • G p q := by
    funext p q
    ext j k
    simp only [F, block, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    cases p <;> cases q
    · show _ = _ * ⟪rows fβ n j, rows fβ n k⟫_ℂ
      rw [rows, rows, on_inner, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [(parts θ).1, lo, map_mul]
      ring
    · show _ = _ * ⟪rows fβ n j, others fβ hb d n k⟫_ℂ
      rw [rows, others, on_inner, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [(parts θ).2.2.1, lo, map_mul]
      ring
    · show _ = _ * ⟪others fβ hb d n j, rows fβ n k⟫_ℂ
      rw [rows, others, on_inner, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [(parts θ).2.2.2, lo, map_mul, map_mul]
      ring
    · show _ = _ * ⟪rows fβ n j, rows fβ n k⟫_ℂ
      rw [rows, rows, on_inner, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      rw [(parts θ).2.1, lo, map_mul]
      ring
  have SF : (fun x y => block (fun θ => (shape α ν x y (τ + ρ * Real.cos θ) : ℂ)) (n + 1)) = fun x y => ∑ p, ∑ q, (back x p * forth q y) • F p q := by
    funext x y
    ext j k
    simp only [F, block, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
    have i : ∀ p q, Integrable (fun θ => (back x p * forth q y) * (conj (rim θ ^ (j : ℕ)) * rim θ ^ (k : ℕ) * mold α ν (τ + ρ * Real.cos θ) p q)) around := fun p q =>
      averaged (continuous_const.mul (((Complex.continuous_conj.comp (Mild.pow _)).mul (Mild.pow _)).mul (mold_continuous α0 ν0 τ p q)))
    simp only [← integral_finset_sum _ fun q _ => i _ q]
    rw [← integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => i p q]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    beta_reduce
    rw [← mold_shape, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Fintype.sum_bool]
    ring
  have lG : lump F = (ratio α ν ρ τ : ℂ) • lump G := by
    rw [FG, lump, lump, Matrix.fromBlocks_smul]
  have q0 : 0 < (ratio α ν ρ τ)⁻¹ ^ 2 := by positivity
  have D := pair_det fβ (arc_real τ) hb q0 (arc_unit α0 ν0 ρ0 τ) n
  have D' : (lump G).det = _ := D
  rw [classical_lump, SF, det_lump, lG, Matrix.det_smul, D', Fintype.card_sum, Fintype.card_fin, small]
  have one : (ratio α ν ρ τ : ℂ) ^ (n + 1 + (n + 1)) * (((ratio α ν ρ τ)⁻¹ ^ 2 : ℝ) : ℂ) ^ (n + 1) = 1 := by
    push_cast
    rw [← two_mul, pow_mul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ kc, one_pow, one_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at one ⊢
  linear_combination ((size (arc α ν ρ τ) (n + 1) : ℂ) * (size (-arc α ν ρ τ) (n + 1) : ℂ) * (1 + ((‖lead α ν ρ τ‖ ^ 2 / (ratio α ν ρ τ)⁻¹ ^ 2 : ℝ) : ℂ) • (leftover fβ hb n * reached fβ hb n)).det) * one

/-! ### The value of the limit -/

omit α0 ν0 in
/-- The size of the product of the two factors. -/
theorem cross_norm {A B : ℝ} (A0 : 0 < A) (B0 : 0 < B) : (‖1 - eye A ρ τ * eye B ρ τ‖ * ‖1 - conj (eye A ρ τ) * eye B ρ τ‖) ^ 2 = (1 - ‖eye A ρ τ‖ ^ 2 * ‖eye B ρ τ‖ ^ 2) ^ 2 * (1 - 16 * ‖eye A ρ τ‖ ^ 2 * ‖eye B ρ τ‖ ^ 2 * τ ^ 2 / (ρ ^ 2 * (1 + ‖eye A ρ τ‖ ^ 2) ^ 2 * (1 + ‖eye B ρ τ‖ ^ 2) ^ 2)) := by
  have n : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have a := (eye_parts (ρ := ρ) A0 τ).1
  have b := (eye_parts (ρ := ρ) B0 τ).1
  have na := n (eye A ρ τ)
  have nb := n (eye B ρ τ)
  rw [mul_pow, n (1 - _), n (1 - _)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  generalize ‖eye A ρ τ‖ ^ 2 = S at *
  generalize ‖eye B ρ τ‖ ^ 2 = T at *
  have S0 : 0 ≤ S := by rw [na]; positivity
  have T0 : 0 ≤ T := by rw [nb]; positivity
  have ra : (eye A ρ τ).re = -2 * τ * S / (ρ * (1 + S)) := by rw [eq_div_iff (by positivity)]; linarith
  have rb : (eye B ρ τ).re = -2 * τ * T / (ρ * (1 + T)) := by rw [eq_div_iff (by positivity)]; linarith
  have ia : (eye A ρ τ).im ^ 2 = S - (eye A ρ τ).re ^ 2 := by linarith
  have ib : (eye B ρ τ).im ^ 2 = T - (eye B ρ τ).re ^ 2 := by linarith
  set x := (eye A ρ τ).re
  set y := (eye B ρ τ).re
  have e : ((1 - (x * y - (eye A ρ τ).im * (eye B ρ τ).im)) ^ 2 + (0 - (x * (eye B ρ τ).im + (eye A ρ τ).im * y)) ^ 2) * ((1 - (x * y - -(eye A ρ τ).im * (eye B ρ τ).im)) ^ 2 + (0 - (x * (eye B ρ τ).im + -(eye A ρ τ).im * y)) ^ 2) = (1 + S * T - 2 * x * y) ^ 2 - 4 * (S - x ^ 2) * (T - y ^ 2) := by
    rw [← ia, ← ib]
    have s : S = x ^ 2 + (eye A ρ τ).im ^ 2 := by linarith
    have t : T = y ^ 2 + (eye B ρ τ).im ^ 2 := by linarith
    rw [s, t]
    ring
  rw [e, ra, rb]
  field_simp
  ring

omit α0 ν0 in
theorem square_norm {A : ℝ} (A0 : 0 < A) : ‖1 - eye A ρ τ ^ 2‖ ^ 2 = 16 * (‖eye A ρ τ‖ ^ 2) ^ 2 / (1 + ‖eye A ρ τ‖ ^ 2) ^ 2 * ((wide A ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) / ρ ^ 4) := by
  have n : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have a := (eye_parts (ρ := ρ) A0 τ).1
  have na := n (eye A ρ τ)
  have s0 := eye_pos A0 ρ0 τ
  rw [wide_eye A0 ρ0 τ, n (1 - _), pow_two (eye A ρ τ)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  have S0 : 0 < ‖eye A ρ τ‖ ^ 2 := by positivity
  generalize ‖eye A ρ τ‖ ^ 2 = S at *
  have ra : (eye A ρ τ).re = -2 * τ * S / (ρ * (1 + S)) := by rw [eq_div_iff (by positivity)]; linarith
  have ia : (eye A ρ τ).im ^ 2 = S - (eye A ρ τ).re ^ 2 := by linarith
  have e : (1 - ((eye A ρ τ).re * (eye A ρ τ).re - (eye A ρ τ).im * (eye A ρ τ).im)) ^ 2 + (0 - ((eye A ρ τ).re * (eye A ρ τ).im + (eye A ρ τ).im * (eye A ρ τ).re)) ^ 2 = (1 - (eye A ρ τ).re ^ 2 + (S - (eye A ρ τ).re ^ 2)) ^ 2 + 4 * (eye A ρ τ).re ^ 2 * (S - (eye A ρ τ).re ^ 2) := by
    rw [← ia]
    ring
  rw [e, ra]
  field_simp
  ring

/-- **The number from the two poles.** -/
theorem excess : 1 + ‖lead α ν ρ τ‖ ^ 2 / (ratio α ν ρ τ)⁻¹ ^ 2 * (left (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ) * right (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ)) = (1 + ‖eye α ρ τ‖ ^ 2) * (1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) / (1 - ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2) := by
  have b0 := later α0 ν0
  have ha := eye_small (ρ := ρ) α0 τ
  have hb := eye_small (ρ := ρ) b0 τ
  have s0 := eye_pos α0 ρ0 τ
  have t0 := eye_pos b0 ρ0 τ
  have H := bow_point ha hb
  have C := cross_norm ρ0 τ α0 b0
  have z1 := eye_size α0 ρ0 τ
  have z2 := eye_size b0 ρ0 τ
  have fs := Twisted.force_sq α0 ν0
  have m0 : 0 < ‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖ := by
    refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
    · simpa using probe_ne (α := conj (eye α ρ τ)) (R := 1) (by rwa [RCLike.norm_conj, mul_one]) hb.le
    · exact probe_ne (R := 1) (by rwa [mul_one]) hb.le
  have n0 : 0 < ‖1 - eye (α + 2 * ν) ρ τ ^ 2‖ := norm_pos_iff.mpr (square_apart hb)
  have l1 : ‖lead α ν ρ τ‖ ^ 2 = 4 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 * force α ν ^ 2 / ρ ^ 2 := by
    rw [lead, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, div_pow, mul_one, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num
  have l2 : left (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ) * right (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ) = ‖eye (α + 2 * ν) ρ τ‖ ^ 2 / (‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖) ^ 2 := by
    have h : ‖lift (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ)‖ ^ 2 = ‖1 - eye (α + 2 * ν) ρ τ ^ 2‖ * (1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) / (‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖) := by
      rw [eq_div_iff m0.ne']
      exact H
    have g := (gap_pos hb).ne'
    rw [left, right, lever, norm_mul, norm_div, mul_pow, div_pow, h]
    field_simp
  rw [l1, l2, C, ratio, fs, z1, z2]
  have S1 : 0 < 1 - ‖eye α ρ τ‖ ^ 2 := gap_pos ha
  have T1 : 0 < 1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := gap_pos hb
  have ST : 0 < 1 - ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := by nlinarith [sq_nonneg ‖eye α ρ τ‖, sq_nonneg ‖eye (α + 2 * ν) ρ τ‖]
  have K : (‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖) ^ 2 ≠ 0 := (pow_pos m0 2).ne'
  rw [C] at K
  have K' := right_ne_zero_of_mul K
  rw [inv_div, div_pow]
  have S0 : 0 < ‖eye α ρ τ‖ ^ 2 := by positivity
  have T0 : 0 < ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := by positivity
  generalize ‖eye α ρ τ‖ ^ 2 = S at *
  generalize ‖eye (α + 2 * ν) ρ τ‖ ^ 2 = T at *
  have k : 1 - 16 * S * T * τ ^ 2 / (ρ ^ 2 * (1 + S) ^ 2 * (1 + T) ^ 2) = (ρ ^ 2 * (1 + S) ^ 2 * (1 + T) ^ 2 - 16 * S * T * τ ^ 2) / (ρ ^ 2 * (1 + S) ^ 2 * (1 + T) ^ 2) := by
    field_simp
  rw [k] at K' ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = ρ ^ 2 * (1 + S) ^ 2 * (1 + T) ^ 2 - 16 * S * T * τ ^ 2 := ⟨_, rfl⟩
  rw [← hw] at K' ⊢
  have w0 : w ≠ 0 := fun h => K' (by rw [h, zero_div])
  have ST' := ST.ne'
  have key : 4 * S * T * ((1 - T) ^ 2 * (ρ ^ 2 / (4 * T) - τ ^ 2 / (1 + T) ^ 2) - (1 - S) ^ 2 * (ρ ^ 2 / (4 * S) - τ ^ 2 / (1 + S) ^ 2)) * ((1 + S) ^ 2 * (1 + T) ^ 2) = (S - T) * (1 - S * T) * w := by
    rw [hw]
    field_simp
    ring
  generalize (1 - T) ^ 2 * (ρ ^ 2 / (4 * T) - τ ^ 2 / (1 + T) ^ 2) - (1 - S) ^ 2 * (ρ ^ 2 / (4 * S) - τ ^ 2 / (1 + S) ^ 2) = Δ at key ⊢
  have l : 4 * T * Δ / ρ ^ 2 / (T / S) * (T / ((1 - S * T) ^ 2 * (w / (ρ ^ 2 * (1 + S) ^ 2 * (1 + T) ^ 2)))) = 4 * S * T * Δ * ((1 + S) ^ 2 * (1 + T) ^ 2) / ((1 - S * T) ^ 2 * w) := by
    field_simp
  rw [l, key]
  field_simp
  ring

/-- **The limit is the rate of clocks.** -/
theorem limit_value : Real.exp (2 * energy (arc α ν ρ τ)) * ((1 + ‖eye α ρ τ‖ ^ 2) * (1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) / (1 - ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2)) ^ 2 = Real.exp (2 * tempo α ν ρ τ) := by
  have b0 := later α0 ν0
  have ha := eye_small (ρ := ρ) α0 τ
  have hb := eye_small (ρ := ρ) b0 τ
  have E := bow_energy ha hb
  have C := cross_norm ρ0 τ α0 b0
  have q1 := square_norm ρ0 τ α0
  have q2 := square_norm ρ0 τ b0
  obtain ⟨u0, v0, pu, pv, o, f, g, -, -, -⟩ := Tempo.all_pos α0 ν0 ρ0 τ
  have wu := wide_eye α0 ρ0 τ
  have wv := wide_eye b0 ρ0 τ
  have s0 := eye_pos α0 ρ0 τ
  have t0 := eye_pos b0 ρ0 τ
  have S1 : 0 < 1 - ‖eye α ρ τ‖ ^ 2 := gap_pos ha
  have T1 : 0 < 1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := gap_pos hb
  have ST : 0 < 1 - ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := by nlinarith [sq_nonneg ‖eye α ρ τ‖, sq_nonneg ‖eye (α + 2 * ν) ρ τ‖]
  have t : Real.exp (2 * tempo α ν ρ τ) ^ 2 = wide α ρ τ * (wide (α + 2 * ν) ρ τ - ρ ^ 2) * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) ^ 2 / (wide (α + 2 * ν) ρ τ * (wide α ρ τ - ρ ^ 2) * ((wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) * (wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2))) := by
    rw [← Real.exp_nat_mul, tempo, show ((2 : ℕ) : ℝ) * (2 * (Real.log (wide α ρ τ * (wide (α + 2 * ν) ρ τ - ρ ^ 2) * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) ^ 2 / (wide (α + 2 * ν) ρ τ * (wide α ρ τ - ρ ^ 2) * ((wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) * (wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2)))) / 4)) = Real.log (wide α ρ τ * (wide (α + 2 * ν) ρ τ - ρ ^ 2) * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) ^ 2 / (wide (α + 2 * ν) ρ τ * (wide α ρ τ - ρ ^ 2) * ((wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) * (wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2)))) by push_cast; ring]
    exact Real.exp_log (by positivity)
  have e : Real.exp (2 * energy (arc α ν ρ τ)) ^ 2 * Real.exp (-(4 * energy (arc α ν ρ τ))) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  refine (pow_left_inj₀ (by positivity) (Real.exp_pos _).le two_ne_zero).mp ?_
  rw [t, mul_pow, eq_div_iff (by positivity)]
  have cr : 1 - 16 * ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 * τ ^ 2 / (ρ ^ 2 * (1 + ‖eye α ρ τ‖ ^ 2) ^ 2 * (1 + ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2) = 16 * ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 / ((1 + ‖eye α ρ τ‖ ^ 2) ^ 2 * (1 + ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2) * ((wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) / ρ ^ 4) := by
    rw [wu, wv]
    field_simp
    ring
  have uf : wide α ρ τ - ρ ^ 2 = ρ ^ 2 * (1 - ‖eye α ρ τ‖ ^ 2) ^ 2 / (4 * ‖eye α ρ τ‖ ^ 2) := by
    rw [wu]
    field_simp
    ring
  have vf : wide (α + 2 * ν) ρ τ - ρ ^ 2 = ρ ^ 2 * (1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2 / (4 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2) := by
    rw [wv]
    field_simp
    ring
  have m4 : (‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖) ^ 4 = ((‖1 - eye α ρ τ * eye (α + 2 * ν) ρ τ‖ * ‖1 - conj (eye α ρ τ) * eye (α + 2 * ν) ρ τ‖) ^ 2) ^ 2 := by ring
  have sq : (‖1 - eye (α + 2 * ν) ρ τ ^ 2‖ * (1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) * (‖1 - eye α ρ τ ^ 2‖ * (1 - ‖eye α ρ τ‖ ^ 2))) ^ 2 = ‖1 - eye (α + 2 * ν) ρ τ ^ 2‖ ^ 2 * ‖1 - eye α ρ τ ^ 2‖ ^ 2 * ((1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) * (1 - ‖eye α ρ τ‖ ^ 2)) ^ 2 := by ring
  rw [m4, C, cr, sq, q1, q2] at E
  have E' : Real.exp (2 * energy (arc α ν ρ τ)) ^ 2 * (16 * (‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2 / (1 + ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2 * ((wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) / ρ ^ 4) * (16 * (‖eye α ρ τ‖ ^ 2) ^ 2 / (1 + ‖eye α ρ τ‖ ^ 2) ^ 2 * ((wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2) / ρ ^ 4)) * ((1 - ‖eye (α + 2 * ν) ρ τ‖ ^ 2) * (1 - ‖eye α ρ τ‖ ^ 2)) ^ 2) = ((1 - ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2 * (16 * ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 / ((1 + ‖eye α ρ τ‖ ^ 2) ^ 2 * (1 + ‖eye (α + 2 * ν) ρ τ‖ ^ 2) ^ 2) * ((wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) / ρ ^ 4))) ^ 2 := by
    rw [← E, ← mul_assoc, show arc α ν ρ τ = bow (eye α ρ τ) (eye (α + 2 * ν) ρ τ) from rfl]
    rw [show arc α ν ρ τ = bow (eye α ρ τ) (eye (α + 2 * ν) ρ τ) from rfl] at e
    rw [e, one_mul]
  rw [uf, vf]
  clear E sq m4 cr uf vf q1 q2 C t e
  generalize wide α ρ τ ^ 2 - ρ ^ 2 * τ ^ 2 = P at *
  generalize wide (α + 2 * ν) ρ τ ^ 2 - ρ ^ 2 * τ ^ 2 = Q at *
  generalize wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2 = O at *
  rw [wu, wv]
  have S0 : 0 < ‖eye α ρ τ‖ ^ 2 := by positivity
  have T0 : 0 < ‖eye (α + 2 * ν) ρ τ‖ ^ 2 := by positivity
  generalize ‖eye α ρ τ‖ ^ 2 = S at *
  generalize ‖eye (α + 2 * ν) ρ τ‖ ^ 2 = T at *
  generalize Real.exp (2 * energy (arc α ν ρ τ)) ^ 2 = X at *
  have ST' := ST.ne'
  have S1' := S1.ne'
  have T1' := T1.ne'
  have X' : X = ((1 - S * T) ^ 2 * (16 * S * T / ((1 + S) ^ 2 * (1 + T) ^ 2) * (O / ρ ^ 4))) ^ 2 / (16 * T ^ 2 / (1 + T) ^ 2 * (Q / ρ ^ 4) * (16 * S ^ 2 / (1 + S) ^ 2 * (P / ρ ^ 4)) * ((1 - T) * (1 - S)) ^ 2) := by
    rw [eq_div_iff (by positivity), E']
  rw [X']
  field_simp

/-- **The determinants go to `e^{2γ}`.** -/
theorem rate_limit : Tendsto (fun N => classical (fun a b t => (shape α ν a b t : ℂ)) (mode N) (ρ, τ)) atTop (𝓝 (Real.exp (2 * tempo α ν ρ τ) : ℂ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [classical_turned α0 ν0 ρ0 τ]
  have n1 := arc_near (ρ := ρ) α0 ν0 τ
  have n2 := Recovered.near_neg n1
  have b1 := ((strong n1).2.comp (tendsto_add_atTop_nat 1)).mul ((strong n2).2.comp (tendsto_add_atTop_nat 1))
  rw [Recovered.energy_neg, ← Real.exp_add, ← two_mul] at b1
  have b2 := small_limit n1.fast (arc_real τ) (eye_small (ρ := ρ) (later α0 ν0) τ) ((‖lead α ν ρ τ‖ ^ 2 / (ratio α ν ρ τ)⁻¹ ^ 2 : ℝ) : ℂ)
  have t := ((Complex.continuous_ofReal.tendsto _).comp b1).mul b2
  have v : ((Real.exp (2 * energy (arc α ν ρ τ)) : ℝ) : ℂ) * (1 + ((‖lead α ν ρ τ‖ ^ 2 / (ratio α ν ρ τ)⁻¹ ^ 2 : ℝ) : ℂ) * (left (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ) * right (arc α ν ρ τ) (eye (α + 2 * ν) ρ τ))) ^ 2 = ((Real.exp (2 * tempo α ν ρ τ) : ℝ) : ℂ) := by
    rw [← limit_value α0 ν0 ρ0 τ, ← excess α0 ν0 ρ0 τ]
    push_cast
    ring
  rw [v] at t
  exact t
end state

#print axioms lump_mul
#print axioms det_lump
#print axioms classical_lump
#print axioms later
#print axioms arc_near
#print axioms ratio_pos
#print axioms arc_load
#print axioms pole_value
#print axioms mold_parts
#print axioms arc_unit
#print axioms mold_continuous
#print axioms arc_real
#print axioms classical_turned
#print axioms cross_norm
#print axioms square_norm
#print axioms excess
#print axioms limit_value
#print axioms rate_limit
end Lumped
