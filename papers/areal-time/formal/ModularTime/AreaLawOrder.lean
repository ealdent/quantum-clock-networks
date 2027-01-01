import ModularTime.AreaLawMoment

/-! Lift finite Hermitian tests to all coefficient spaces by a sum of squares. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open scoped ComplexOrder MatrixOrder

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : ℝ → ℝ} {a : ℝ} {T : Matrix (Fin q) (Fin q) ℂ}

theorem form_gram (A : Matrix (Fin q) (Fin q) ℂ) (p : Fin q → E) :
    form (Aᴴ * A) p = ∑ k, (↑(‖∑ i, A k i • p i‖^2):ℂ) := by
  simp only [← square_self]
  simp_rw [sum_inner,inner_sum]
  simp only [form,Matrix.mul_apply,conjTranspose_apply,sum_mul,
    inner_smul_left,inner_smul_right,← mul_assoc]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (star (A k i))]
  rfl

theorem form_nonneg (ht : T.PosSemidef) (p : Fin q → E) : 0 ≤ (form T p).re := by
  have h := form_gram (CFC.sqrt T) p
  rw [Marks.equal_gram ht] at h
  rw [h,Complex.re_sum]
  exact sum_nonneg fun k _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

theorem rayleigh_lower (hg : Continuous g)
    (ht : (toeplitz q g - (a:ℂ) • 1).PosSemidef) (p : Fin q → E) :
    a * (∑ i, ‖p i‖^2) ≤ ∫ t, g t*‖series 0 p t‖^2 ∂circle := by
  have h := form_nonneg ht p
  rw [diff_form,scalar_form,← expansion hg,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re] at h
  exact sub_nonneg.mp h

theorem rayleigh_upper (hg : Continuous g)
    (ht : ((a:ℂ) • 1 - toeplitz q g).PosSemidef) (p : Fin q → E) :
    (∫ t, g t*‖series 0 p t‖^2 ∂circle) ≤ a * ∑ i, ‖p i‖^2 := by
  have h := form_nonneg ht p
  rw [diff_form,scalar_form,← expansion hg,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re] at h
  exact sub_nonneg.mp h

theorem matrix_test (hg : Continuous g) (hp : ∀ t, 0 < g t)
    (ht : (1 - toeplitz q (fun t => (g t)⁻¹)).PosSemidef) :
    majorizes q g E := by
  have hh : ((↑(1:ℝ):ℂ) • 1 - toeplitz q (fun t => (g t)⁻¹)).PosSemidef := by simpa using ht
  intro p
  simpa only [one_mul] using rayleigh_upper (hg.inv₀ fun t => (hp t).ne') hh p

end ModularTime.Gowdy.HistoryReader.Angles
