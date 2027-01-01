import TorusGravitonBase

/-! # Linear growth and stability of the pair evolution rows -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open Fluct (Family Neighbors rateBound)
open scoped Topology

variable {k T t D : ℝ} {n m : ℕ} {R S : Family}

private theorem coeff_bound (k : ℝ) (ht : |t| ≤ T) :
    |A k t| ≤ |k| * Real.exp (3*T) ∧ |B k t| ≤ |k| * Real.exp (3*T) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have he : |Real.exp t| + |Real.exp (-3*t)| ≤ Real.exp (3*T) + Real.exp (3*T) := by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
  have h (z : ℝ) (hz : |z| ≤ |Real.exp t| + |Real.exp (-3*t)|) :
      |k/2 * z| ≤ |k| * Real.exp (3*T) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (hz.trans he) (by positivity : 0 ≤ |k|/2)).trans
      (by linarith)
  exact ⟨h _ (abs_add_le _ _), h _ (abs_sub _ _)⟩

/-- The same majorant as for the single sheared mode works for this pair. -/
theorem rhs_bound {X : ℕ → ℕ → ℂ} (ht : |t| ≤ T) (hX : Neighbors X n m D) :
    ‖rhs k t X n m‖ ≤ rateBound k T * (↑(n+m : ℕ) + 1) * D := by
  obtain ⟨hA, hB⟩ := coeff_bound k ht
  obtain ⟨h, hnp, hnm, hmp, hmm⟩ := hX
  have hD := (norm_nonneg _).trans h
  have hdiag : ‖2*(n:ℂ) - 2*(m:ℂ)‖ ≤ 2*(n:ℝ) + 2*(m:ℝ) :=
    (norm_sub_le _ _).trans (by simp)
  have hup (j : ℕ) : ‖(j:ℂ) + 1‖ ≤ (j:ℝ) + 1 := (norm_add_le _ _).trans (by simp)
  rw [rhs, norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ |k| * Real.exp (3*T) * ((2*(n:ℝ) + 2*(m:ℝ))*D) +
        |k| * Real.exp (3*T) * ((((n:ℝ)+1)*D + (n:ℝ)*D) + ((m:ℝ)+1)*D + (m:ℝ)*D) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
        exact mul_le_mul hA (mul_le_mul hdiag h (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul hB ?_ (norm_nonneg _) (by positivity)
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
              exact mul_le_mul (hup n) hnp (norm_nonneg _) (by positivity)
            · rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left hnm (by positivity)
          · rw [norm_mul]
            exact mul_le_mul (hup m) hmp (norm_nonneg _) (by positivity)
        · rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left hmm (by positivity)
    _ = |k| * Real.exp (3*T) * (4 * (↑(n+m : ℕ) + 1) - 2) * D := by
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      unfold rateBound
      nlinarith [show 0 ≤ |k| * Real.exp (3*T) by positivity,
        Nat.cast_nonneg (α := ℝ) (n+m)]

theorem rhs_sub (k t : ℝ) (X Y : ℕ → ℕ → ℂ) (n m : ℕ) :
    rhs k t (fun i j => X i j - Y i j) n m = rhs k t X n m - rhs k t Y n m := by
  unfold rhs
  ring

theorem Residual.sub (hR : Residual k T R) (hS : Residual k T S) :
    Residual k T (fun h i j t => R h i j t - S h i j t) := by
  intro n m ε hε
  filter_upwards [hR n m (ε/2) (by positivity), hS n m (ε/2) (by positivity)] with h hr hs
  intro t ht
  obtain ⟨z, hz, hr'⟩ := hr t ht
  obtain ⟨u, hu, hs'⟩ := hs t ht
  refine ⟨z-u, hz.fun_sub hu, ?_⟩
  rw [rhs_sub k t (fun i j => R h i j t) (fun i j => S h i j t), sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hr' hs').trans (by linarith))

#print axioms rhs_bound
#print axioms rhs_sub
#print axioms Residual.sub

end ADM.Quantum.Osgood.Pair
