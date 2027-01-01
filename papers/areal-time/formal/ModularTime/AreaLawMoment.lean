import ModularTime.AreaMarkRoot
import ModularTime.AreaLawTest

/-! A Fourier weight becomes a Toeplitz form on Hilbert-valued polynomial
coefficients with no dimension assumption. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : ℝ → ℝ}

def coefficient (g : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ t, (g t:ℂ)*harmonic k t ∂circle

def toeplitz (q : ℕ) (g : ℝ → ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => coefficient g (delta i j)

def form (T : Matrix (Fin q) (Fin q) ℂ) (p : Fin q → E) :=
  ∑ i, ∑ j, T i j * ⟪p i,p j⟫_ℂ

theorem expansion (hg : Continuous g) (p : Fin q → E) :
    (↑(∫ t, g t*‖series 0 p t‖^2 ∂circle):ℂ) = form (toeplitz q g) p := by
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,series_square,mul_sum,← mul_assoc]
  have hi (i j : Fin q) : Integrable
      (fun t => (g t:ℂ)*harmonic (delta i j) t * ⟪p i,p j⟫_ℂ) circle :=
    (circle_int ((Complex.continuous_ofReal.comp hg).mul (harmonic_cont _))).mul_const _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

theorem diff_form (A B : Matrix (Fin q) (Fin q) ℂ) (p : Fin q → E) :
    form (A-B) p = form A p - form B p := by
  simp only [form,Matrix.sub_apply,sub_mul,sum_sub_distrib]

theorem scalar_form (a : ℝ) (p : Fin q → E) :
    form ((a:ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)) p = ↑(a * ∑ i, ‖p i‖^2) := by
  rw [form,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _),Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,square_self,Complex.ofReal_mul]
  intro j _ hj
  rw [Matrix.smul_apply,Matrix.one_apply_ne hj.symm,smul_zero,zero_mul]

end ModularTime.Gowdy.HistoryReader.Angles
