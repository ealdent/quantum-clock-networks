import TorusFluctODEExplicit

/-! # Local growth of the five matrix entries in one equation -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

variable {a T t D : ℝ} {n m : ℕ} {R S : Family}

/-- Uniform coefficient for a row of total index `p` after factoring out `p+1`. -/
def rateBound (a T : ℝ) : ℝ := 1 + 4 * (|a| * Real.exp (3*T))

theorem one_le_rateBound (a T : ℝ) : 1 ≤ rateBound a T := by
  unfold rateBound
  exact le_add_of_nonneg_right (by positivity)

theorem rateBound_pos (a T : ℝ) : 0 < rateBound a T :=
  zero_lt_one.trans_le (one_le_rateBound a T)

theorem lambda_bound (a : ℝ) (ht : |t| ≤ T) :
    |lambda a t| ≤ |a| * Real.exp (3*T) := by
  rw [lambda, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1]))
    (abs_nonneg _)

/-- The evolution at `(n,m)` couples only to the entry itself and its four neighbours. -/
def Neighbors (X : ℕ → ℕ → ℂ) (n m : ℕ) (D : ℝ) : Prop :=
  ‖X n m‖ ≤ D ∧ ‖X (n+1) m‖ ≤ D ∧ ‖X (n-1) m‖ ≤ D ∧
  ‖X n (m+1)‖ ≤ D ∧ ‖X n (m-1)‖ ≤ D

theorem rhs_bound {X : ℕ → ℕ → ℂ} (ht : |t| ≤ T) (hX : Neighbors X n m D) :
    ‖rhs a t X n m‖ ≤ rateBound a T * (↑(n+m : ℕ) + 1) * D := by
  obtain ⟨h, hnp, hnm, hmp, hmm⟩ := hX
  have hD := (norm_nonneg _).trans h
  have hdiag : ‖2*(n:ℂ) - 2*(m:ℂ)‖ ≤ 2*(n:ℝ) + 2*(m:ℝ) := by
    apply (norm_sub_le _ _).trans
    simp
  have hup (j : ℕ) : ‖(b j:ℂ)‖ ≤ (j:ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (b_pos j)]
    exact b_le j
  have hdown (j : ℕ) : ‖(d j:ℂ)‖ ≤ (j:ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (d_bounds j).1]
    exact (d_bounds j).2
  rw [rhs, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |a| * Real.exp (3*T) *
        (((((2*(n:ℝ) + 2*(m:ℝ)) * D + ((n:ℝ)+1)*D) + (n:ℝ)*D)
          + ((m:ℝ)+1)*D) + (m:ℝ)*D) := by
      refine mul_le_mul (lambda_bound a ht) ?_ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
              exact mul_le_mul hdiag h (norm_nonneg _) (by positivity)
            · rw [norm_mul]
              exact mul_le_mul (hup n) hnp (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul (hdown n) hnm (norm_nonneg _) (by positivity)
        · rw [norm_mul]
          exact mul_le_mul (hup m) hmp (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul (hdown m) hmm (norm_nonneg _) (by positivity)
    _ = |a| * Real.exp (3*T) * (4 * (↑(n+m : ℕ) + 1) - 2) * D := by
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      unfold rateBound
      nlinarith [show 0 ≤ |a| * Real.exp (3*T) by positivity,
        (Nat.cast_nonneg (α := ℝ) (n+m))]

theorem rhs_sub (a t : ℝ) (X Y : ℕ → ℕ → ℂ) (n m : ℕ) :
    rhs a t (fun i j => X i j - Y i j) n m = rhs a t X n m - rhs a t Y n m := by
  unfold rhs
  ring

theorem Residual.sub (hR : Residual a T R) (hS : Residual a T S) :
    Residual a T (fun h i j t => R h i j t - S h i j t) := by
  intro n m ε hε
  filter_upwards [hR n m (ε/2) (by positivity), hS n m (ε/2) (by positivity)] with h hr hs
  intro t ht
  obtain ⟨z, hz, hr'⟩ := hr t ht
  obtain ⟨u, hu, hs'⟩ := hs t ht
  refine ⟨z-u, hz.fun_sub hu, ?_⟩
  rw [rhs_sub a t (fun i j => R h i j t) (fun i j => S h i j t), sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hr' hs').trans (by linarith))

#print axioms rhs_bound
#print axioms Residual.sub

end ADM.Quantum.Osgood.Fluct
