import Model
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FinCases

/- When the positive operators of a quantum system form a light cone. -/
namespace Four
open Matrix Light Model
open scoped ComplexOrder

/-! ## Two levels -/

/-- The Hermitian matrix with coordinates t, x, y, z. -/
noncomputable def pauli : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![(v 0 + v 3 : ℂ), v 1 - v 2 * Complex.I; v 1 + v 2 * Complex.I, v 0 - v 3]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pauli_hermitian (v : Fin 4 → ℝ) : (pauli v).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Complex.conj_ofReal]; ring

theorem pauli_onto (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.IsHermitian) : ∃ v, pauli v = M := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  have h2 := congrFun (congrFun h 1) 0
  simp only [conjTranspose_apply, Complex.star_def] at h0 h1 h2
  refine ⟨![((M 0 0).re + (M 1 1).re) / 2, (M 1 0).re, (M 1 0).im, ((M 0 0).re - (M 1 1).re) / 2], ?_⟩
  have i0 : (M 0 0).im = 0 := Complex.conj_eq_iff_im.mp h0
  have i1 : (M 1 1).im = 0 := Complex.conj_eq_iff_im.mp h1
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [pauli, i0]; ring
  · show pauli _ 0 1 = M 0 1
    rw [← congrFun (congrFun h 0) 1, conjTranspose_apply, Complex.star_def]
    apply Complex.ext <;> simp [pauli]
  · apply Complex.ext <;> simp [pauli]
  · apply Complex.ext <;> simp [pauli, i1]; ring

/-- **The positive operators of a two-level system are the light cone of a
    spacetime with three dimensions of space.** -/
theorem positive (v : Fin 4 → ℝ) : (pauli v).PosSemidef ↔ v ∈ cone 3 := by
  have q : ∀ x : Fin 2 → ℂ, star x ⬝ᵥ pauli v *ᵥ x =
      (((v 0 + v 3) * Complex.normSq (x 0) + (v 0 - v 3) * Complex.normSq (x 1) +
        2 * (v 1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          v 2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) : ℝ) : ℂ) := fun x => by
    apply Complex.ext <;>
      simp [pauli, dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply] <;> ring
  have cone4 : v ∈ cone 3 ↔ 0 ≤ v 0 ∧ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by
    show _ ∧ ∑ i : Fin 3, v i.succ ^ 2 ≤ _ ↔ _
    rw [Fin.sum_univ_three]; rfl
  rw [cone4]
  constructor
  · rintro ⟨-, h⟩
    have h : ∀ x : Fin 2 → ℂ, 0 ≤ (v 0 + v 3) * Complex.normSq (x 0) + (v 0 - v 3) * Complex.normSq (x 1) +
        2 * (v 1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          v 2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) := fun x => by
      have := h x
      rw [q] at this
      exact_mod_cast this
    have a := h ![1, 0]
    have b := h ![0, 1]
    simp [Complex.normSq_apply] at a b
    have c := h ![(v 0 - v 3 : ℝ), ⟨-v 1, -v 2⟩]
    have d := h ![⟨-v 1, v 2⟩, (v 0 + v 3 : ℝ)]
    simp [Complex.normSq_apply] at c d
    refine ⟨by linarith, ?_⟩
    have s : 0 ≤ v 0 := by linarith
    rcases s.eq_or_lt with e | s
    · have z : v 3 = 0 := by linarith
      rw [← e, z] at c
      have f := h ![1, ⟨-v 1, -v 2⟩]
      simp [Complex.normSq_apply, ← e, z] at f
      rw [← e, z]; nlinarith
    · by_contra lt
      push_neg at lt
      have : (2 * v 0) * (v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      nlinarith
  · rintro ⟨t, h⟩
    refine ⟨pauli_hermitian v, fun x => ?_⟩
    rw [q]
    have a : 0 ≤ v 0 + v 3 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have b : 0 ≤ v 0 - v 3 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have : 0 ≤ (v 0 + v 3) * Complex.normSq (x 0) + (v 0 - v 3) * Complex.normSq (x 1) +
        2 * (v 1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          v 2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) := by
      simp only [Complex.normSq_apply]
      generalize (x 0).re = p; generalize (x 0).im = q; generalize (x 1).re = r; generalize (x 1).im = s
      have h : v 1 ^ 2 + v 2 ^ 2 ≤ (v 0 + v 3) * (v 0 - v 3) := by linarith
      rcases a.eq_or_lt with e | a
      · rw [← e, zero_mul] at h
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        rw [← e, h1, h2]
        nlinarith [mul_nonneg b (add_nonneg (mul_self_nonneg r) (mul_self_nonneg s))]
      · refine nonneg_of_mul_nonneg_right (a := v 0 + v 3) ?_ a
        nlinarith [sq_nonneg ((v 0 + v 3) * p + v 1 * r + v 2 * s), sq_nonneg ((v 0 + v 3) * q + v 1 * s - v 2 * r),
          mul_nonneg (sub_nonneg.mpr h) (add_nonneg (mul_self_nonneg r) (mul_self_nonneg s))]
    exact_mod_cast this

/-! ## More than two levels -/

/-- Two different light rays have something of every direction between them. -/
theorem fat {m : ℕ} {x y : Fin (m + 1) → ℝ} (hx : x ∈ cone m) (hy : y ∈ cone m) (ne : y 0 • x ≠ x 0 • y)
    (v : Fin (m + 1) → ℝ) : ∃ ε : ℝ, 0 < ε ∧ x + y - ε • v ∈ cone m := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m => x i.succ) fun i => y i.succ
  set X := ∑ i : Fin m, x i.succ ^ 2
  set Y := ∑ i : Fin m, y i.succ ^ 2
  set D := ∑ i : Fin m, x i.succ * y i.succ
  have hx2 : X ≤ x 0 ^ 2 := hx.2
  have hy2 : Y ≤ y 0 ^ 2 := hy.2
  have X0 : 0 ≤ X := Finset.sum_nonneg fun i _ => sq_nonneg _
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : D ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    rw [mul_pow]; exact cs.trans (mul_le_mul hx2 hy2 Y0 (sq_nonneg _))
  have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hx.1 hy.1)).2
  have e : ∑ i : Fin m, (x + y) i.succ ^ 2 = X + Y + 2 * D := by
    simp only [X, Y, D]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  have strict : ∑ i : Fin m, (x + y) i.succ ^ 2 < (x + y) 0 ^ 2 := by
    rw [e, Pi.add_apply]
    by_contra le
    push_neg at le
    have e1 : X = x 0 ^ 2 := by nlinarith
    have e2 : Y = y 0 ^ 2 := by nlinarith
    have e3 : D = x 0 * y 0 := by nlinarith
    refine ne (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mul_comm]
    have s : ∑ i : Fin m, (y 0 * x i.succ - x 0 * y i.succ) ^ 2 = 0 := by
      have : ∑ i : Fin m, (y 0 * x i.succ - x 0 * y i.succ) ^ 2 = y 0 ^ 2 * X + x 0 ^ 2 * Y - 2 * (x 0 * y 0) * D := by
        simp only [X, Y, D]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, e1, e2, e3]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp s i (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have pos : 0 < (x + y) 0 := by
    have h : 0 ≤ (x + y) 0 := add_nonneg hx.1 hy.1
    rcases h.eq_or_lt with z | z
    · rw [← z, zero_pow two_ne_zero, e] at strict
      have : 0 ≤ X + Y + 2 * D := by
        rw [← e]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    · exact z
  have op : IsOpen {ε : ℝ | 0 < (x + y - ε • v) 0 ∧
      ∑ i : Fin m, (x + y - ε • v) i.succ ^ 2 < (x + y - ε • v) 0 ^ 2} := by
    have h1 : IsOpen {ε : ℝ | 0 < (x + y - ε • v) 0} := isOpen_lt (by fun_prop) (by fun_prop)
    have h2 : IsOpen {ε : ℝ | ∑ i : Fin m, (x + y - ε • v) i.succ ^ 2 < (x + y - ε • v) 0 ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.inter h2
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.mp op 0 (by simpa using ⟨pos, strict⟩)
  have := hδ (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  exact ⟨δ / 2, by positivity, this.1.le, this.2.le⟩

variable {N m : ℕ}

/-- **With three levels or more the positive operators are not a light
    cone**, in any number of dimensions. -/
theorem not_round (Q : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (onto : ∀ M : Matrix (Fin N) (Fin N) ℂ, M.IsHermitian → ∃ v, Q v = M)
    (later : ∀ v, (Q v).PosSemidef ↔ v ∈ cone m) : N ≤ 2 := by
  by_contra three
  push_neg at three
  let E : Fin N → Matrix (Fin N) (Fin N) ℂ := fun k => diagonal (Pi.single k 1)
  have psd : ∀ k, (E k).PosSemidef := fun k => PosSemidef.diagonal fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  let c : Fin N := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ca : c ≠ a := by simp [a, c]
  have cb : c ≠ b := by simp [b, c]
  obtain ⟨x, hx⟩ := onto (E a) (psd a).1
  obtain ⟨y, hy⟩ := onto (E b) (psd b).1
  obtain ⟨v, hv⟩ := onto (E c) (psd c).1
  have cx : x ∈ cone m := (later x).mp (by rw [hx]; exact psd a)
  have cy : y ∈ cone m := (later y).mp (by rw [hy]; exact psd b)
  have zero_first : ∀ w ∈ cone m, w 0 = 0 → w = 0 := fun w hw h => by
    refine (cone_order m).noloop w hw ⟨by rw [Pi.neg_apply, h, neg_zero], ?_⟩
    simpa using hw.2
  obtain ⟨ε, ε0, h⟩ := fat cx cy (fun e => by
    have h1 := congrArg (fun M => M a a) (congrArg Q e)
    simp only [map_smul, hx, hy, E, smul_apply, diagonal_apply_eq, Pi.single_eq_same, Pi.single_eq_of_ne ab,
      smul_zero, Complex.real_smul, mul_one, Complex.ofReal_eq_zero] at h1
    have := congrArg (fun M => M b b) hy
    simp [zero_first y cy h1, E] at this) v
  have p := ((later _).mpr h).2 (Pi.single c 1)
  rw [mulVec_single_one, ← Pi.single_star, single_dotProduct, map_sub, map_add, map_smul, hx, hy, hv] at p
  simp only [E, sub_apply, add_apply, smul_apply, diagonal_apply_eq, Pi.single_eq_same, Pi.single_eq_of_ne ca,
    Pi.single_eq_of_ne cb, Complex.real_smul, mul_one, add_zero, zero_sub, star_one, one_mul, col_apply] at p
  have : (0 : ℝ) ≤ -ε := by exact_mod_cast p
  linarith

/-- **Three dimensions of space.** Let the differences of the readings be the
    observables of a quantum system with N levels, at least two, and let
    later mean positive. If this is the order of a spacetime with a largest
    speed, the system has two levels and space has three dimensions. -/
theorem three (Q : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hermitian : ∀ v, (Q v).IsHermitian)
    (onto : ∀ M : Matrix (Fin N) (Fin N) ℂ, M.IsHermitian → ∃ v, Q v = M)
    (later : ∀ v, (Q v).PosSemidef ↔ v ∈ cone m) (two : 2 ≤ N) : N = 2 ∧ m = 3 := by
  have e : N = 2 := le_antisymm (not_round Q onto later) two
  subst e
  refine ⟨rfl, ?_⟩
  have inj : ∀ {n : ℕ} (P : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ v, (P v).PosSemidef ↔ v ∈ cone n) → Function.Injective P := fun P h => by
    refine (injective_iff_map_eq_zero P).mpr fun v hv => ?_
    refine (cone_order _).noloop v ((h v).mp (by rw [hv]; exact PosSemidef.zero)) ((h _).mp ?_)
    rw [map_neg, hv, neg_zero]; exact PosSemidef.zero
  have same : LinearMap.range Q = LinearMap.range pauli := by
    ext M
    constructor
    · rintro ⟨v, rfl⟩; exact pauli_onto _ (hermitian v)
    · rintro ⟨v, rfl⟩; exact onto _ (pauli_hermitian v)
  have h1 := LinearMap.finrank_range_of_inj (inj Q later)
  have h2 := LinearMap.finrank_range_of_inj (inj (n := 3) pauli positive)
  rw [same, h2, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  omega

#print axioms pauli_onto
#print axioms positive
#print axioms fat
#print axioms not_round
#print axioms three
end Four
