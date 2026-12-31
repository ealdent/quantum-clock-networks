import SignalInfo.Extension.Rephase

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {X : CMat (Fin 3)} {p₃ : Fin 3 → ℝ} {x : Vectors 3 d}

theorem signChanges (a : X.IsHermitian) (nz : triple X ≠ 0)
    (δ : ℝ) (ab : |δ| = 1) (pr : triple X = ↑(δ * ‖triple X‖)) :
    ∃ w : Fin 3 → ℂ, (∀ i, ‖w i‖ = 1) ∧
      ∀ i j, star (w i) * X i j * w j = toComplex (signedForm X δ) i j := by
  unfold triple at nz pr
  simp only [ne_eq,mul_eq_zero,not_or] at nz
  let w : Fin 3 → ℂ := ![1, (δ:ℂ) * star (X 0 1) / ↑‖X 0 1‖, (δ:ℂ) * X 2 0 / ↑‖X 2 0‖]
  have k : (‖X 0 1‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz.1.1
  have l : (‖X 2 0‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz.2
  have d : (δ:ℂ)^2 = 1 := by exact_mod_cast (by rw [← sq_abs,ab,one_pow] : δ^2 = 1)
  have m (i) : ‖w i‖ = 1 := by
    fin_cases i <;> simp [w,ab,nz.1.1,nz.2]
  let B := fun i j => star (w i) * X i j * w j
  have j0 (i j) (h : i ≠ j) : toComplex (signedForm X δ) i j = (δ:ℂ) * ↑‖X i j‖ := by
    simp [toComplex,signedForm,h]
  have e0 : B 0 1 = (δ:ℂ) * ↑‖X 0 1‖ := by
    simp [B,w]
    field_simp
    linear_combination (δ:ℂ) * Complex.mul_conj' (X 0 1)
  have e1 : B 1 2 = (δ:ℂ) * ↑‖X 1 2‖ := by
    simp only [norm_mul,Complex.ofReal_mul] at pr
    simp [B,w]
    field_simp
    linear_combination (δ:ℂ)^2 * pr + (δ:ℂ)*↑‖X 0 1‖*↑‖X 1 2‖*↑‖X 2 0‖*d
  have e2 : B 2 0 = (δ:ℂ) * ↑‖X 2 0‖ := by
    simp [B,w]
    field_simp
    linear_combination (δ:ℂ) * Complex.mul_conj' (X 2 0)
  have rev (i j) (h : B i j = (δ:ℂ)* ↑‖X i j‖) : B j i = (δ:ℂ) * ↑‖X j i‖ := by
    have s : B j i = star (B i j) := by
      simp only [B,star_mul',star_star,a.apply]; ring
    rw [s,h,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,
      ← a.apply j i,norm_star]
  refine ⟨w,m,fun i j => ?_⟩
  by_cases r : i = j
  · subst j
    have im := congrArg Complex.im (a.apply i i)
    simp only [Complex.star_def,Complex.conj_im] at im
    have dr : ((X i i).re:ℂ) = X i i := by apply Complex.ext <;> simp; linarith
    rw [mul_right_comm,Complex.star_def,Complex.conj_mul',m]
    simp [signedForm,toComplex,dr]
  rw [j0 i j r]
  change B i j = _
  fin_cases i <;> fin_cases j <;>
    first | exact e0 | exact e1 | exact e2 | exact rev _ _ e0 | exact rev _ _ e1 |
      exact rev _ _ e2 | exact (r rfl).elim

end SignalRead.Extension
