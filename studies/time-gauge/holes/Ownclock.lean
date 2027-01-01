import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- **A pair that brings its own time.** So far an energy was always put in by hand. This page needs none. There is one state of two parts, and nothing else. Every such state can be written as a sum of pairs `(k, k)` with weights `p k`: whenever the left part is in its state `k`, so is the right part. The weights alone define a movement of the left part, and one of the right part. Together the two movements leave the state as it is. So the state is an unchanging universe for an energy that it brings along itself, minus the logarithm of the weights. -/
namespace Ownclock
open scoped InnerProductSpace ComplexConjugate Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {κ : Type*} [Fintype κ]

/-- The phase that the weight `p` gets in the time `t`. The energy is `-log p`. -/
noncomputable def phase (p t : ℝ) : ℂ := Complex.exp ((t * Real.log p : ℝ) * Complex.I)

theorem phase_norm (p t : ℝ) : ‖phase p t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (p s t : ℝ) : phase p (s + t) = phase p s * phase p t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_undo (p t : ℝ) : phase p t * phase p (-t) = 1 := by rw [← phase_add, add_neg_cancel]; simp [phase]

/-- The state of the pair: left part and right part always agree. -/
noncomputable def pair (b : OrthonormalBasis (κ × κ) ℂ V) (p : κ → ℝ) : V := ∑ k, (Real.sqrt (p k) : ℂ) • b (k, k)

/-- A movement that gives the state `(j, k)` of the two parts the phase `f j k`. -/
noncomputable def move (b : OrthonormalBasis (κ × κ) ℂ V) (f : κ → κ → ℂ) (v : V) : V := ∑ q : κ × κ, (f q.1 q.2 * ⟪b q, v⟫_ℂ) • b q

theorem move_basis [DecidableEq κ] (b : OrthonormalBasis (κ × κ) ℂ V) (f : κ → κ → ℂ) (j k : κ) : move b f (b (j, k)) = f j k • b (j, k) := by
  rw [move, Finset.sum_eq_single (j, k)]
  · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp
  · intro q _ hq
    rw [b.orthonormal.2 hq, mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem move_pair (b : OrthonormalBasis (κ × κ) ℂ V) (f : κ → κ → ℂ) (p : κ → ℝ) : move b f (pair b p) = ∑ k, (f k k * Real.sqrt (p k)) • b (k, k) := by
  classical
  have add : ∀ (s : Finset κ) (g : κ → V), move b f (∑ k ∈ s, g k) = ∑ k ∈ s, move b f (g k) := fun s g => by
    simp only [move, inner_sum, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_comm
  have smul : ∀ (c : ℂ) v, move b f (c • v) = c • move b f v := fun c v => by
    simp only [move, inner_smul_right, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun q _ => by congr 1; ring
  rw [pair, add]
  exact Finset.sum_congr rfl fun k _ => by rw [smul, move_basis, smul_smul, mul_comm]

/-- **Every pair is an unchanging universe of its own.** The left part moves with the energy `-log p`, the right part moves with the same energy the other way. The pair as a whole does not change. No energy has been put in. -/
theorem unchanging (b : OrthonormalBasis (κ × κ) ℂ V) (p : κ → ℝ) (t : ℝ) : move b (fun j _ => phase (p j) t) (move b (fun _ k => phase (p k) (-t)) (pair b p)) = pair b p := by
  classical
  have e : move b (fun _ k => phase (p k) (-t)) (pair b p) = ∑ k, (phase (p k) (-t) * Real.sqrt (p k)) • b (k, k) := move_pair b _ p
  have add : ∀ (s : Finset κ) (g : κ → V), move b (fun j _ => phase (p j) t) (∑ k ∈ s, g k) = ∑ k ∈ s, move b (fun j _ => phase (p j) t) (g k) := fun s g => by
    simp only [move, inner_sum, Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_comm
  have smul : ∀ (c : ℂ) v, move b (fun j _ => phase (p j) t) (c • v) = c • move b (fun j _ => phase (p j) t) v := fun c v => by
    simp only [move, inner_smul_right, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun q _ => by congr 1; ring
  rw [e, add, pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul, move_basis, smul_smul]
  congr 1
  calc _ = phase (p k) t * phase (p k) (-t) * Real.sqrt (p k) := by ring
    _ = _ := by rw [phase_undo, one_mul]

/-- **Other energies fit as well.** Give each state `k` of the left part any phase, and the state `k` of the right part the opposite one. The pair does not change. So the state alone allows many energies. That minus the logarithm of the weight is the natural one is shown on the page about rules. -/
theorem others (b : OrthonormalBasis (κ × κ) ℂ V) (p : κ → ℝ) {f : κ → ℂ} (unit : ∀ k, ‖f k‖ = 1) : move b (fun j k => f j * conj (f k)) (pair b p) = pair b p := by
  rw [move_pair, pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
  simp

/-- What the state of the pair has in common with itself after the left part has moved for the time `t`. -/
theorem moment (b : OrthonormalBasis (κ × κ) ℂ V) {p : κ → ℝ} (pos : ∀ k, 0 ≤ p k) (t : ℝ) : ⟪pair b p, move b (fun j _ => phase (p j) t) (pair b p)⟫_ℂ = ∑ k, (p k : ℂ) * phase (p k) t := by
  classical
  rw [move_pair, pair, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.sum_eq_single k (fun l _ h => by rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (fun e => h (congrArg Prod.fst e).symm), mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ k) h), inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1, Complex.conj_ofReal]
  have s : (Real.sqrt (p k) : ℂ) * Real.sqrt (p k) = p k := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pos k)]
  calc _ = phase (p k) t * ((Real.sqrt (p k) : ℂ) * Real.sqrt (p k)) := by simp; ring
    _ = _ := by rw [s, mul_comm]

/-- **When the pair has a time of its own.** The left part really moves, that is, not all moments are the same up to a phase, exactly if two of the weights are different. If all weights are equal the pair brings no time along. -/
theorem moves (b : OrthonormalBasis (κ × κ) ℂ V) {p : κ → ℝ} (pos : ∀ k, 0 < p k) : (∀ t, ∃ c : ℂ, move b (fun j _ => phase (p j) t) (pair b p) = c • pair b p) ↔ ∀ j k, p j = p k := by
  classical
  have coord : ∀ (f : κ → ℂ) j, ⟪b (j, j), ∑ k, f k • b (k, k)⟫_ℂ = f j := fun f j => by
    rw [inner_sum, Finset.sum_eq_single j (fun l _ h => by rw [inner_smul_right, b.orthonormal.2 (fun e => h (congrArg Prod.fst e).symm), mul_zero]) (fun h => absurd (Finset.mem_univ j) h), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    simp
  constructor
  · intro h
    have same : ∀ t j k, phase (p j) t = phase (p k) t := fun t j k => by
      obtain ⟨c, hc⟩ := h t
      rw [move_pair, pair, Finset.smul_sum] at hc
      simp only [smul_smul] at hc
      have a : ∀ i, phase (p i) t = c := fun i => by
        have e := congrArg (fun v => ⟪b (i, i), v⟫_ℂ) hc
        simp only [coord] at e
        exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos i)).ne') e
      rw [a j, a k]
    intro j k
    by_contra ne
    have ln : Real.log (p j) - Real.log (p k) ≠ 0 := sub_ne_zero.mpr fun e => ne (Real.log_injOn_pos (pos j) (pos k) e)
    have s := same (Real.pi / (Real.log (p j) - Real.log (p k))) j k
    have q : phase (p j) (Real.pi / (Real.log (p j) - Real.log (p k))) = -phase (p k) (Real.pi / (Real.log (p j) - Real.log (p k))) := by
      rw [phase, phase, ← Complex.exp_add_pi_mul_I]
      congr 1
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      field_simp
      ring
    rw [q] at s
    have z : phase (p k) (Real.pi / (Real.log (p j) - Real.log (p k))) = 0 := by
      have : (2 : ℂ) * phase (p k) (Real.pi / (Real.log (p j) - Real.log (p k))) = 0 := by linear_combination -s
      simpa using this
    have n := phase_norm (p k) (Real.pi / (Real.log (p j) - Real.log (p k)))
    rw [z, norm_zero] at n
    exact zero_ne_one n
  · intro h t
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨o⟩⟩
    · exact ⟨1, by rw [move_pair, pair]; simp⟩
    · refine ⟨phase (p o) t, ?_⟩
      rw [move_pair, pair, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, h k o]

/-- **How fast the own time runs.** Its speed is the spread of the logarithms of the weights. If they lie close together, the pair needs a long time before anything is different. `m` can be any number; the bound is best if it is the average of the logarithms. -/
theorem pace {p : κ → ℝ} (pos : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1) (m t : ℝ) : 1 - t ^ 2 / 2 * ∑ k, p k * (Real.log (p k) - m) ^ 2 ≤ ‖∑ k, (p k : ℂ) * phase (p k) t‖ := by
  have turn : ‖∑ k, (p k : ℂ) * phase (p k) t‖ = ‖Complex.exp ((-(t * m) : ℝ) * Complex.I) * ∑ k, (p k : ℂ) * phase (p k) t‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have re : (Complex.exp ((-(t * m) : ℝ) * Complex.I) * ∑ k, (p k : ℂ) * phase (p k) t).re = ∑ k, p k * Real.cos (t * (Real.log (p k) - m)) := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phase, mul_left_comm, ← Complex.exp_add, Complex.re_ofReal_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 3
    push_cast
    ring
  rw [turn]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [re]
  calc _ = ∑ k, p k * (1 - (t * (Real.log (p k) - m)) ^ 2 / 2) := by
        have e : ∑ k, p k * (1 - (t * (Real.log (p k) - m)) ^ 2 / 2) = ∑ k, p k - t ^ 2 / 2 * ∑ k, p k * (Real.log (p k) - m) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [e, total]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos) (pos k)

variable [DecidableEq κ]

/-- **Any other time must respect the weights.** Now let both parts move in any way at all, the left one by `U` and the right one by `W`. As a matrix, the state of the pair is diagonal with the entries `r k`, the square roots of the weights. If the pair does not change, up to a phase `c`, then `U` never connects states with different weights. -/
theorem respects {U W : Matrix κ κ ℂ} (hW : W * Wᴴ = 1) {r : κ → ℝ} (pos : ∀ k, 0 ≤ r k) {c : ℂ} (c1 : ‖c‖ = 1) (hU : Uᴴ * U = 1) (still : U * Matrix.diagonal (fun k => (r k : ℂ)) * W = c • Matrix.diagonal (fun k => (r k : ℂ))) {j k : κ} (differ : r j ≠ r k) : U j k = 0 := by
  set D : Matrix κ κ ℂ := Matrix.diagonal (fun k => (r k : ℂ)) with hD
  have Dh : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have cc : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, c1]; simp
  have sq : U * (D * D) * Uᴴ = D * D := by
    have h := congrArg (fun M => M * Mᴴ) still
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Dh, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
    rw [show star c * c = 1 from (mul_comm _ _).trans cc, one_smul] at h
    calc _ = U * D * (W * Wᴴ) * (D * Uᴴ) := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D * W * (Wᴴ * (D * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = _ := h
  have com : U * (D * D) = D * D * U := by
    calc _ = U * (D * D) * (Uᴴ * U) := by rw [hU, Matrix.mul_one]
      _ = U * (D * D) * Uᴴ * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [sq]
  have e := congrFun (congrFun com j) k
  rw [hD, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have f : U j k * ((r k : ℂ) * r k - r j * r j) = 0 := by linear_combination e
  rcases mul_eq_zero.mp f with h | h
  · exact h
  · exfalso
    apply differ
    have h' : (r k : ℝ) * r k = r j * r j := by
      have : ((r k * r k : ℝ) : ℂ) = ((r j * r j : ℝ) : ℂ) := by push_cast; linear_combination h
      exact Complex.ofReal_inj.mp this
    exact (mul_self_inj (pos j) (pos k)).mp h'.symm

/-- **Equal weights leave everything open.** If all weights are equal, every movement of the left part can be undone by the right part. Such a state favours no movement, and so it singles out no time. -/
theorem open_ (U : Matrix κ κ ℂ) (hU : U * Uᴴ = 1) (r : ℝ) : U * Matrix.diagonal (fun _ => (r : ℂ)) * Uᴴ = Matrix.diagonal (fun _ => (r : ℂ)) := by
  have d : Matrix.diagonal (fun _ : κ => (r : ℂ)) = (r : ℂ) • 1 := by rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]; congr 1; funext; simp
  rw [d, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

#print axioms phase_norm
#print axioms phase_add
#print axioms phase_undo
#print axioms move_basis
#print axioms move_pair
#print axioms unchanging
#print axioms others
#print axioms moment
#print axioms moves
#print axioms pace
#print axioms respects
#print axioms open_
end Ownclock
