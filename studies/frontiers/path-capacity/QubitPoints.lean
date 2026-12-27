import Frontiers.path_capacity.extensions.QubitNoise

/-! A pair of Bloch vectors (±x,0,z). All entries are real.
Positivity follows from A=A²+(det A)I and does not require division
by a population or a positive determinant. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead PathCode Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

def point (x z : ℝ) : Q := !![(1+(z:ℂ))/2,(x:ℂ)/2;(x:ℂ)/2,(1-(z:ℂ))/2]
variable {x z w : ℝ}

theorem point_trace (x z : ℝ) : (point x z).trace = 1 := by
  simp [trace,point,Fin.sum_univ_two]
  ring

theorem point_herm (x z : ℝ) : (point x z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [point]

theorem point_det (x z : ℝ) : (point x z).det = (((1-x^2-z^2)/4 : ℝ) : ℂ) := by
  simp [det_fin_two,point]
  ring

theorem point_pos (h : x^2 + z^2 ≤ 1) : (point x z).PosSemidef := by
  have p : 0 ≤ (point x z).det := by
    rw [point_det,Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨by linarith,rfl⟩
  have e : point x z = (point x z)ᴴ * point x z + (point x z).det • (1 : Q) := by
    rw [(point_herm x z).eq,point_det]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [point] <;> ring
  exact e.symm ▸ (posSemidef_conjTranspose_mul_self _).add (PosSemidef.one.smul p)

theorem point_height (a : 0 ≤ w) (e : x^2+z^2+w^2=1) : height (point x z) = w := by
  have k := point_pos (show x^2+z^2 ≤ 1 by linarith [sq_nonneg w])
  apply (sq_eq_sq₀ (height_range k (point_trace x z)).1 a).mp
  rw [height_sq k,point_det,Complex.ofReal_re]
  linarith

def reflected (h : x^2+z^2 ≤ 1) : Ensemble 2 (Fin 2) where
  state := ![point x z,point (-x) z]
  ps i := by
    fin_cases i
    · exact point_pos h
    · exact point_pos (by rw [neg_sq];exact h)
  tr i := by fin_cases i <;> exact point_trace _ _

theorem half_mix (h : x^2+z^2 ≤ 1) : (reflected h).mix fair = point 0 z := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Ensemble.mix,fair,point,reflected,Fin.sum_univ_two] <;> ring

theorem half_height (h : x^2+z^2 ≤ 1) (a : 0 ≤ w) (e : x^2+z^2+w^2=1)
    (i : Fin 2) : height ((reflected h).state i) = w := by
  fin_cases i
  · exact point_height a e
  · exact point_height a (by rw [neg_sq]; exact e)

end
end PathQubit
