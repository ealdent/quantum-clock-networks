import TorusGravitonEdgeBase

/-! # Flux across the tapered pair moments -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000

variable {L : ℕ} {X : ℕ → ℕ → ℂ}

/-- A first difference with the creation and annihilation factors. The lower
endpoint vanishes by the index factor, the upper endpoint by the taper. -/
private theorem flux_difference (L : ℕ) (F : ℕ → ℂ) :
    (∑ j ∈ range L, (taper L j : ℂ) *
      (((j:ℂ) + 1) * F (j+1) - (j:ℂ) * F j)) =
    ∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * F (j+1) := by
  let G (j : ℕ) := (taper L j : ℂ) * (j:ℂ) * F j
  calc
    _ = ∑ j ∈ range L, (((((j:ℝ) + 1) / L : ℝ) : ℂ) * F (j+1) +
          (G (j+1) - G j)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have step : taper L j = taper L (j+1) + 1 / (L:ℝ) := by
        unfold taper
        rw [show L - j = L - (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_div]
      dsimp only [G]
      rw [step]
      push_cast
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub]
      simp [G, taper]

theorem moment_rhs_zero (L : ℕ) (k t : ℝ) (X : ℕ → ℕ → ℂ) :
    moment L 0 (rhs k t X) = Complex.I * (B k t:ℂ) *
      ∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * (X (j+1) j - X j (j+1)) := by
  have hf := flux_difference L (fun j => X j (j-1) - X (j-1) j)
  simp only [Nat.add_sub_cancel] at hf
  rw [← hf, moment, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [rhs, Nat.add_zero]
  ring

theorem moment_rhs_one (L : ℕ) (k t : ℝ) (X : ℕ → ℕ → ℂ) :
    moment L 1 (rhs k t X) = Complex.I *
      (-2 * (A k t:ℂ) * moment L 1 X + (B k t:ℂ) *
        (-moment L 0 X + (∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * X (j+1) (j+1)) -
          moment L 2 X - ∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * X j (j+2))) := by
  let F (j : ℕ) := X j j - X (j-1) (j+1)
  calc
    _ = Complex.I * (-2 * (A k t:ℂ) * moment L 1 X + (B k t:ℂ) *
          (-moment L 0 X - moment L 2 X +
            ∑ j ∈ range L, (taper L j : ℂ) *
              (((j:ℂ) + 1) * F (j+1) - (j:ℂ) * F j))) := by
      simp only [moment, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [rhs, F, Nat.add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        Nat.add_assoc, one_add_one_eq_two]
      ring
    _ = _ := by
      rw [flux_difference]
      simp only [F, Nat.add_sub_cancel, Nat.add_assoc, one_add_one_eq_two, mul_sub,
        sum_sub_distrib]
      ring

private theorem flux_taper_le (hL : 0 < L) (n : ℕ) : taper L n ≤ 1 := by
  have h : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [taper, div_le_iff₀ h, one_mul]
  exact_mod_cast Nat.sub_le L n

private theorem flux_taper_compl (hL : 0 < L) {j : ℕ} (hj : j < L) :
    1 - taper L j = (j:ℝ) / L := by
  have h : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [taper, Nat.cast_sub hj.le, sub_div, div_self h.ne', sub_sub_cancel]

private theorem flux_diag_nonneg
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2) (n : ℕ) :
    0 ≤ (X n n).re := by
  linarith only [norm_nonneg (X n n), hX n n]

/-- The mass missed by the taper also covers the two possible end indices. -/
theorem flux_deficit (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    (∑ j ∈ range (L+2), (1 - taper L j) * (X j j).re) ≤ 1 - (moment L 0 X).re := by
  have ht : (∑ j ∈ range (L+2), taper L j * (X j j).re) = (moment L 0 X).re := by
    rw [sum_range_succ, sum_range_succ]
    simp [moment, Complex.re_sum, taper]
  simp only [sub_mul, one_mul, sum_sub_distrib, ht]
  exact sub_le_sub hs le_rfl

theorem flux_tail_le (hL : 0 < L) (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    (∑ j ∈ range L, (j:ℝ) / L * (X j j).re) + (X L L).re + (X (L+1) (L+1)).re ≤
      1 - (moment L 0 X).re := by
  have ht := flux_deficit hs
  rw [sum_range_succ, sum_range_succ] at ht
  have he : (∑ j ∈ range L, (1 - taper L j) * (X j j).re) =
      ∑ j ∈ range L, (j:ℝ) / L * (X j j).re :=
    sum_congr rfl fun j hj => by rw [flux_taper_compl hL (mem_range.mp hj)]
  rw [he] at ht
  simpa [taper] using ht

private theorem flux_deficit_nonneg (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    0 ≤ 1 - (moment L 0 X).re :=
  (sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (flux_taper_le hL j))
    (flux_diag_nonneg hX j)).trans (flux_deficit hs)

private theorem flux_deficit_norm (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    ‖1 - moment L 0 X‖ = 1 - (moment L 0 X).re := by
  have hi (n : ℕ) : (X n n).im = 0 := by
    apply Complex.abs_re_eq_norm.mp
    exact (Complex.abs_re_le_norm _).antisymm
      (by linarith only [hX n n, le_abs_self (X n n).re])
  have h0 : (1 - moment L 0 X).im = 0 := by simp [moment, Complex.im_sum, hi]
  rw [← Complex.abs_re_eq_norm.mpr h0, Complex.sub_re, Complex.one_re,
    abs_of_nonneg (flux_deficit_nonneg hL hX hs)]

/-- Translate either index by at most two. At index j+d the missed part of
the taper dominates j/L. The extra 1/L costs at most 1/L in total. -/
private theorem flux_shift_le (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) {d : ℕ} (hd : d ≤ 2) :
    (∑ j ∈ range L, ((j:ℝ) + 1) / L * (X (j+d) (j+d)).re) ≤
      1 - (moment L 0 X).re + 1 / (L:ℝ) := by
  let g (n : ℕ) := (1 - taper L n + 1 / (L:ℝ)) * (X n n).re
  have hg (n : ℕ) : 0 ≤ g n := mul_nonneg
    (add_nonneg (sub_nonneg.mpr (flux_taper_le hL n)) (by positivity)) (flux_diag_nonneg hX n)
  calc
    _ ≤ ∑ j ∈ range L, g (d+j) := by
      refine sum_le_sum fun j hj => ?_
      have ht : taper L (j+d) ≤ taper L j := by
        unfold taper
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.le_add_right j d) L)) (by positivity)
      dsimp only [g]
      rw [Nat.add_comm d j]
      refine mul_le_mul_of_nonneg_right ?_ (flux_diag_nonneg hX _)
      rw [add_div, ← flux_taper_compl hL (mem_range.mp hj)]
      gcongr
    _ ≤ ∑ j ∈ range (d+L), g j := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hg j)
    _ ≤ ∑ j ∈ range (L+2), g j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => hg j
    _ ≤ _ := by
      simp only [g, add_mul, sum_add_distrib, ← mul_sum]
      exact add_le_add (flux_deficit hs) (mul_le_of_le_one_right (by positivity) hs)

private theorem flux_entry_le (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    ‖∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * X (j+a) (j+b)‖ ≤
      1 - (moment L 0 X).re + 1 / (L:ℝ) := by
  calc
    _ ≤ ∑ j ∈ range L, ((((j:ℝ) + 1) / L * (X (j+a) (j+a)).re +
          ((j:ℝ) + 1) / L * (X (j+b) (j+b)).re) / 2) := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      have h : 0 ≤ ((j:ℝ) + 1) / L := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h, ← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hX _ _) h
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      linarith only [flux_shift_le hL hX hs ha, flux_shift_le hL hX hs hb]

/-- The zeroth moment has just the two boundary currents. -/
theorem norm_moment_rhs_zero (k t : ℝ) (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    ‖moment L 0 (rhs k t X)‖ ≤ 3 * |B k t| * (1 - (moment L 0 X).re + 1 / (L:ℝ)) := by
  rw [moment_rhs_zero, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_comm (3:ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [mul_sub, sum_sub_distrib]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := flux_entry_le hL hX hs (a := 1) (b := 0) (by decide) (by decide)
  have h₂ := flux_entry_le hL hX hs (a := 0) (b := 1) (by decide) (by decide)
  have h₃ : 0 ≤ 1 / (L:ℝ) := by positivity
  simp only [Nat.add_zero] at h₁ h₂
  linarith only [h₁, h₂, h₃, flux_deficit_nonneg hL hX hs]

/-- The diagonal deficit and two boundary currents control the first moment
after removing its bulk evolution. -/
theorem norm_moment_rhs_one (k t : ℝ) (hL : 0 < L)
    (hX : ∀ n m, ‖X n m‖ ≤ ((X n n).re + (X m m).re) / 2)
    (hs : ∑ j ∈ range (L+2), (X j j).re ≤ 1) :
    ‖moment L 1 (rhs k t X) - (-Complex.I *
      (2 * (A k t:ℂ) * moment L 1 X + (B k t:ℂ) * (1 + moment L 2 X)))‖ ≤
      3 * |B k t| * (1 - (moment L 0 X).re + 1 / (L:ℝ)) := by
  calc
    _ = ‖Complex.I * (B k t:ℂ) *
          (1 - moment L 0 X +
            (∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * X (j+1) (j+1)) -
             ∑ j ∈ range L, ((((j:ℝ) + 1) / L : ℝ) : ℂ) * X j (j+2))‖ := by
      rw [moment_rhs_one]
      congr 1
      ring
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_comm (3:ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)) (abs_nonneg _)
      rw [flux_deficit_norm hL hX hs]
      have h₁ := flux_entry_le hL hX hs (a := 1) (b := 1) (by decide) (by decide)
      have h₂ := flux_entry_le hL hX hs (a := 0) (b := 2) (by decide) (by decide)
      have h₃ : 0 ≤ 1 / (L:ℝ) := by positivity
      simp only [Nat.add_zero] at h₂
      linarith only [h₁, h₂, h₃]

/-- A pointwise derivative estimate needs only entries on this single band. -/
theorem moment_residual (L d : ℕ) (k t ε : ℝ) (R : ℕ → ℕ → ℝ → ℂ)
    (h : ∀ j < L, ∃ z : ℂ, HasDerivAt (R j (j+d)) z t ∧
      ‖z - rhs k t (fun i m => R i m t) j (j+d)‖ ≤ ε) :
    ∃ z : ℂ, HasDerivAt (fun s => moment L d (fun i m => R i m s)) z t ∧
      ‖z - moment L d (rhs k t (fun i m => R i m t))‖ ≤ (L:ℝ) * ε := by
  choose! Z hZ hε using h
  refine ⟨∑ j ∈ range L, (taper L j : ℂ) * Z j, ?_, ?_⟩
  · exact HasDerivAt.fun_sum (u := range L)
      (A := fun j s => (taper L j : ℂ) * R j (j+d) s)
      fun j hj => (hZ j (mem_range.mp hj)).const_mul _
  · rw [moment, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _j ∈ range L, ε := by
        refine norm_sum_le_of_le _ fun j hj => ?_
        have hj' := mem_range.mp hj
        have ht : 0 ≤ taper L j := by unfold taper; positivity
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
        exact (mul_le_of_le_one_left (norm_nonneg _) (flux_taper_le (by omega) j)).trans (hε j hj')
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

#print axioms moment_rhs_zero
#print axioms moment_rhs_one
#print axioms flux_deficit
#print axioms flux_tail_le
#print axioms norm_moment_rhs_zero
#print axioms norm_moment_rhs_one
#print axioms moment_residual

end ADM.Quantum.Osgood.Pair.Edge
