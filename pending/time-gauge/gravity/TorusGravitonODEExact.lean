import TorusGravitonBase

/-! # Exact solution of the pair hierarchy from a disk-valued Riccati solution -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology ComplexConjugate

variable {k : ℝ} {v : ℝ → ℂ}

theorem solution_initial (hv : Squeeze k v) (n m : ℕ) :
    solution v n m 0 = if n = 0 ∧ m = 0 then 1 else 0 := by
  cases n <;> cases m <;> simp [solution, hv.initial]

theorem solution_bound (hv : Squeeze k v) (n m : ℕ) (t : ℝ) :
    ‖solution v n m t‖ ≤ 1 := by
  have hp (j : ℕ) : ‖v t‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (hv.inside t).le
  simp only [solution, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hp 2))]
  exact mul_le_one₀ (mul_le_one₀ (sub_le_self _ (sq_nonneg _)) (by positivity) (hp n))
    (by positivity) (hp m)

/-- At each time the matrix is the outer product of a normalized sequence with itself. -/
theorem solution_rank_one (hv : Squeeze k v) (t : ℝ) :
    ∃ a : ℕ → ℂ, HasSum (fun n => ‖a n‖ ^ 2) 1 ∧
      ∀ n m : ℕ, solution v n m t = conj (a n) * a m := by
  have hlt : ‖v t‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (hv.inside t) (by decide)
  have hgap := sub_pos.mpr hlt
  refine ⟨fun n => (Real.sqrt (1 - ‖v t‖ ^ 2) : ℂ) * v t ^ n, ?_, ?_⟩
  · have hs := (hasSum_geometric_of_lt_one (sq_nonneg _) hlt).mul_left (1 - ‖v t‖ ^ 2)
    rw [mul_inv_cancel₀ hgap.ne'] at hs
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hgap.le,
      pow_right_comm ‖v t‖ _ 2]
    exact hs
  · intro n m
    have hs := congrArg Complex.ofReal (Real.sq_sqrt hgap.le)
    rw [Complex.ofReal_pow] at hs
    rw [solution, ← hs, map_mul, map_pow, Complex.conj_ofReal]
    ring

/-- The differential equation is independent of the chosen launch. -/
structure DiskMotion (k : ℝ) (v : ℝ → ℂ) : Prop where
  inside : ∀ t, ‖v t‖ < 1
  motion : ∀ t, HasDerivAt v
    (-Complex.I * (2*(A k t:ℂ)*v t + (B k t:ℂ)*(1+(v t)^2))) t

theorem Squeeze.diskMotion (hv : Squeeze k v) : DiskMotion k v := ⟨hv.inside,hv.motion⟩

private theorem conj_motion (hv : DiskMotion k v) (t : ℝ) :
    HasDerivAt (fun x => conj (v x))
      (Complex.I * (2 * (A k t : ℂ) * conj (v t) +
        (B k t : ℂ) * (1 + conj (v t) ^ 2))) t := by
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hv.motion t)
  change HasDerivAt (fun x => conj (v x)) (conj _) t at hc
  simpa only [map_mul, map_neg, map_add, map_pow, map_ofNat, map_one,
    Complex.conj_I, neg_neg, Complex.conj_ofReal] using hc

private theorem weight_deriv (hv : DiskMotion k v) (t : ℝ) :
    HasDerivAt (fun x => ((1 - ‖v x‖ ^ 2 : ℝ) : ℂ))
      (Complex.I * (B k t : ℂ) * (conj (v t) - v t) * ((1 - ‖v t‖ ^ 2 : ℝ) : ℂ)) t := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm, ← Complex.mul_conj]
  apply (((hv.motion t).fun_mul (conj_motion hv t)).const_sub 1).congr_deriv
  ring

/-- Both signs of the power equation, including the zero mode and all zeros of `u`. -/
private theorem power_motion {u : ℝ → ℂ} {t : ℝ} {d : ℂ}
    (hu : HasDerivAt u (d * (2 * (A k t : ℂ) * u t + (B k t : ℂ) * (1 + u t ^ 2))) t)
    (n : ℕ) : HasDerivAt (fun x => u x ^ n)
      (d * (2 * (A k t : ℂ) * n * u t ^ n +
        (B k t : ℂ) * ((n : ℂ) * u t ^ (n-1) + (n : ℂ) * u t ^ (n+1)))) t := by
  apply (hu.fun_pow n).congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ _ (n+1), pow_succ _ n]
    ring

theorem DiskMotion.solution_deriv (hv : DiskMotion k v) (n m : ℕ) (t : ℝ) :
    HasDerivAt (solution v n m) (rhs k t (fun i j => solution v i j t) n m) t := by
  have hn := power_motion (conj_motion hv t) n
  have hm := power_motion (hv.motion t) m
  apply (((weight_deriv hv t).fun_mul hn).fun_mul hm).congr_deriv
  simp only [rhs, solution, pow_succ]
  ring

theorem solution_deriv (hv : Squeeze k v) (n m : ℕ) (t : ℝ) :
    HasDerivAt (solution v n m) (rhs k t (fun i j => solution v i j t) n m) t :=
  hv.diskMotion.solution_deriv n m t

#print axioms DiskMotion.solution_deriv

theorem solution_approx (hv : Squeeze k v) (T : ℝ) : Approx k T (fun _ => solution v) where
  bound _ _ n m t _ := solution_bound hv n m t
  initial _ _ := solution_initial hv
  residual := by
    intro n m ε hε
    exact Eventually.of_forall fun _ t _ =>
      ⟨_, solution_deriv hv n m t, by rw [sub_self, norm_zero]; exact hε.le⟩

#print axioms solution_initial
#print axioms solution_bound
#print axioms solution_rank_one
#print axioms solution_deriv
#print axioms solution_approx

end ADM.Quantum.Osgood.Pair
