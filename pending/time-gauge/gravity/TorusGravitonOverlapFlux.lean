import TorusGravitonOverlapBase

/-! # Finite cancellation for the pair generator -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open scoped ComplexConjugate
open Finset
variable {k t r M ε : ℝ} {L : ℕ} {P Q D : ℕ → ℕ → ℂ}

/-- Outgoing flux through the cut between indices `j-1` and `j`. -/
def overlapEdge (p q : ℕ → ℂ) (j : ℕ) : ℂ :=
  (j : ℂ) * (conj (p (j-1)) * q j - conj (p j) * q (j-1))

private theorem edge_telescope (p q : ℕ → ℂ) (L : ℕ) :
    ∑ j ∈ range L, (overlapEdge p q (j+1) - overlapEdge p q j) =
      overlapEdge p q L := by
  rw [sum_range_sub]
  simp [overlapEdge]

private theorem flux_entry (k t : ℝ) (P Q : ℕ → ℕ → ℂ) (n m : ℕ) :
    conj (rhs k t P n m) * Q n m + conj (P n m) * rhs k t Q n m =
      Complex.I * (B k t : ℂ) *
        ((overlapEdge (fun i => P i m) (fun i => Q i m) (n+1) -
          overlapEdge (fun i => P i m) (fun i => Q i m) n) -
          (overlapEdge (P n) (Q n) (m+1) - overlapEdge (P n) (Q n) m)) := by
  simp only [rhs, overlapEdge, map_mul, map_add, map_sub, map_one, map_ofNat,
    map_natCast, Complex.conj_ofReal, Complex.conj_I, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The diagonal cancels pointwise. Each interior link cancels with its reverse. -/
theorem overlap_flux_identity (k t : ℝ) (L : ℕ) (P Q : ℕ → ℕ → ℂ) :
    (∑ n ∈ range L, ∑ m ∈ range L,
      (conj (rhs k t P n m) * Q n m + conj (P n m) * rhs k t Q n m)) =
      Complex.I * (B k t : ℂ) *
        ((∑ m ∈ range L, overlapEdge (fun i => P i m) (fun i => Q i m) L) -
          ∑ n ∈ range L, overlapEdge (P n) (Q n) L) := by
  simp_rw [flux_entry, ← mul_sum]
  conv_lhs =>
    enter [2, 2, n]
    rw [sum_sub_distrib]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [edge_telescope]

private theorem overlap_range_bound {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ j < L, ‖f j‖ ≤ C) :
    ‖∑ j ∈ range L, f j‖ ≤ (L : ℝ) * C := by
  refine (norm_sum_le_of_le (range L) (n := fun _ => C)
    (fun j hj => h j (mem_range.mp hj))).trans_eq ?_
  simp

private theorem edge_bound {p q : ℕ → ℂ} (hr₀ : 0 ≤ r) (hr : r ≤ 1)
    (hp : ∀ j, ‖p j‖ ≤ r^j) (hq : ∀ j, ‖q j‖ ≤ 1) (L : ℕ) :
    ‖overlapEdge p q L‖ ≤ (L : ℝ) * (r^(L-1) + r^(L-1)) := by
  rw [overlapEdge, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    (Nat.cast_nonneg _)
  · rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq _)).trans (hp _)
  · rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq _)).trans
      ((hp _).trans (pow_le_pow_of_le_one hr₀ hr (Nat.sub_le _ _)))

private theorem flux_bound (L : ℕ) (hr₀ : 0 ≤ r) (hr : r ≤ 1) (hB : |B k t| ≤ M)
    (hP : ∀ n m, ‖P n m‖ ≤ r^n ∧ ‖P n m‖ ≤ r^m) (hQ : ∀ n m, ‖Q n m‖ ≤ 1) :
    ‖∑ n ∈ range L, ∑ m ∈ range L,
      (conj (rhs k t P n m) * Q n m + conj (P n m) * rhs k t Q n m)‖ ≤
        4 * M * (L : ℝ)^2 * r^(L-1) := by
  rw [overlap_flux_identity, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hM := (abs_nonneg _).trans hB
  refine (mul_le_mul hB ((norm_sub_le _ _).trans (add_le_add
    (overlap_range_bound (fun m _ =>
      edge_bound hr₀ hr (fun i => (hP i m).1) (fun i => hQ i m) L))
    (overlap_range_bound (fun n _ =>
      edge_bound hr₀ hr (fun j => (hP n j).2) (hQ n) L)))) (norm_nonneg _) hM).trans_eq ?_
  ring

/-- Local derivative estimate with an entrywise error on the square only. -/
theorem overlap_rhs_bound (hr₀ : 0 ≤ r) (hr : r ≤ 1) (hB : |B k t| ≤ M)
    (hP : ∀ n m, ‖P n m‖ ≤ r^n ∧ ‖P n m‖ ≤ r^m) (hQ : ∀ n m, ‖Q n m‖ ≤ 1)
    (hD : ∀ n m, n < L → m < L → ‖D n m - rhs k t Q n m‖ ≤ ε) :
    ‖∑ n ∈ range L, ∑ m ∈ range L,
      (conj (rhs k t P n m) * Q n m + conj (P n m) * D n m)‖ ≤
        (L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1) := by
  have herr : ‖∑ n ∈ range L, ∑ m ∈ range L,
      conj (P n m) * (D n m - rhs k t Q n m)‖ ≤ (L : ℝ)^2 * ε := by
    rw [sq, mul_assoc]
    refine overlap_range_bound fun n hn => overlap_range_bound fun m hm => ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((hP n m).1.trans (pow_le_one₀ hr₀ hr))).trans (hD n m hn hm)
  have hs := (norm_add_le _ _).trans (add_le_add herr (flux_bound L hr₀ hr hB hP hQ))
  refine le_trans (le_of_eq ?_) hs
  simp only [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  ring

#print axioms overlap_flux_identity
#print axioms overlap_rhs_bound

end ADM.Quantum.Osgood.Pair
