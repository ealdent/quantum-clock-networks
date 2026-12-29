import SignalInfo.Extension.CycleOptimal

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {X : CMat (Fin 3)} {p₃ : Fin 3 → ℝ} {x : Vectors 3 d}

theorem shiftedLower (a : M.PosDef) (t : ℝ) (l : 0 ≤ t) :
    M.det.re ≤ (shiftI t M).det.re := by
  have z : shiftI 0 M = M := by simp [shiftI]
  conv_lhs => rw [← z]
  rw [shiftedDet a.isHermitian,shiftedDet a.isHermitian]
  exact prod_le_prod (fun i _ => add_nonneg (a.eigenvalues_pos i).le le_rfl)
    (fun i _ => add_le_add_left l _)

def phaseForm (Y : CMat (Fin 3)) (z : ℂ) : CMat (Fin 3) :=
  !![Y 0 0, ↑‖Y 0 1‖, star z;
     ↑‖Y 0 1‖, Y 1 1, ↑‖Y 1 2‖;
     z, ↑‖Y 1 2‖, Y 2 2]

theorem varyTriple (a : X.PosDef) (nz : triple X ≠ 0)
    {r : ℝ} (lo : -‖triple X‖ ≤ r) (hi : r ≤ ‖triple X‖)
    (safe : 0 < X.det.re + 2*(r-(triple X).re)) :
    ∃ Y : CMat (Fin 3), Y.PosDef ∧ (∀ i, Y i i = X i i) ∧
      (∀ i j, ‖Y i j‖ = ‖X i j‖) ∧
      ∀ t : ℝ, (shiftI t Y).det.re = (shiftI t X).det.re + 2*(r-(triple X).re) := by
  let w : ℂ := ⟨r,Real.sqrt (‖triple X‖^2-r^2)⟩
  have nw : ‖w‖ = ‖triple X‖ := by
    have s : ‖w‖^2 = ‖triple X‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change r*r+Real.sqrt _ * Real.sqrt _ = _
      rw [Real.mul_self_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ ‖triple X‖+r by linarith)])]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp s
  let b := ‖X 0 1‖*‖X 1 2‖
  have bp : 0 < b := by
    have h := norm_pos_iff.mpr nz
    rw [triple,norm_mul,norm_mul] at h
    exact pos_of_mul_pos_left h (norm_nonneg _)
  let z := w / (b : ℂ)
  have zn : ‖z‖ = ‖X 2 0‖ := by
    unfold z
    rw [norm_div,nw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp,
      div_eq_iff bp.ne',triple,norm_mul,norm_mul,mul_comm _ b]
  let Y := phaseForm X z
  have g := a.isHermitian
  have yh : Y.IsHermitian := by
    have hx (i) : (starRingEnd ℂ) (X i i) = X i i := g.apply i i
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y,phaseForm,hx]
  have e (i) : Y i i = X i i := by fin_cases i <;> rfl
  have m (i j) : ‖Y i j‖ = ‖X i j‖ := by
    have s (i j) : ‖X i j‖ = ‖X j i‖ := by rw [← g.apply i j,norm_star]
    fin_cases i <;> fin_cases j <;>
      simp [Y,phaseForm,zn, s 1 0,s 2 1,s 0 2]
  have t3 : triple Y = w := by
    change (‖X 0 1‖:ℂ) * ↑‖X 1 2‖ * (w / (b:ℂ)) = _
    rw [← Complex.ofReal_mul]
    exact mul_div_cancel₀ w (by exact_mod_cast bp.ne' : (b:ℂ) ≠ 0)
  have k (t : ℝ) : (shiftI t Y).det.re = (shiftI t X).det.re + 2*(r-(triple X).re) := by
    rw [tripleDet yh,tripleDet g]
    simp only [t3,m,e,w]
    ring
  refine ⟨Y,posFromShift yh ?_,e,m,k⟩
  intro t h
  rw [k]
  exact safe.trans_le (add_le_add_right (shiftedLower a t h) _)

end SignalRead.Extension
