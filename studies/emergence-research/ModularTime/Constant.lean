import ModularTime.Snapshots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite samples from a one-parameter family of phases with
arbitrary distinct frequencies. Generically, the only combinations
of constant modulus are single lines. All phases here are coupled
through a *single* real date at each sample. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

def line (F : K → ℝ) (T : J → ℝ) (i : K) (l : J) := turn (F i*T l)

theorem live (F : K → ℝ) (T : J → ℝ) (i : K) (l : J) : line F T i l ≠ 0 :=
  Complex.exp_ne_zero _

theorem radius (F : K → ℝ) (T : J → ℝ) (i : K) (l : J) : ‖line F T i l‖ = 1 := modulus _

variable {F : Sites d → ℝ} {T : J → ℝ}

def rigidFamily (F : Sites d → ℝ) (T : J → ℝ) :=
  ∀ a : Sites d → ℂ, (∃ r, ∀ i, ‖(∑ j, a j • line F T j : J → ℂ) i‖ = r) → ¬ several a

def pitch (F : Sites d → ℝ) (i : Sites d) := 2*π*F i

theorem encode (F : Sites d → ℝ) (T : J → ℝ) (i j : Sites d) (l : J) :
    cell (pitch F) (fun _ _ => 1) (T l) (i,j) = line F T i l * conj (line F T j l) := by
  have k : gap (pitch F) i j = F i - F j := by
    unfold gap pitch
    field_simp
  rw [cell_turn,k,one_mul]
  simp only [line,turn,add_mul,mul_add,neg_mul,mul_neg,sub_eq_add_neg,phase_add,phase_neg]

theorem energy (F : Sites d → ℝ) (T : J → ℝ) (a : Sites d → ℂ) (l : J) :
    population (pitch F) (fun _ _ => 1) (fun i => conj (a i)) (T l) =
    ‖(∑ j, a j • line F T j : J → ℂ) l‖^2 := by
  have k : sumDeriv (pitch F) (fun _ _ => 1) (fun i => conj (a i)) 0 (T l) =
      (∑ j, a j * line F T j l) * conj (∑ j, a j * line F T j l) := by
    unfold sumDeriv
    rw [Fintype.sum_prod_type,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [coefficient,encode F T i j l,pow_zero,mul_one,map_mul,starRingEnd_self_apply]
    ring
  rw [population,k,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul]

theorem generic (simple : Function.Injective F) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, rigidFamily F T := by
  have inj : Function.Injective (pitch F) :=
    fun _ _ e => simple (mul_left_cancel₀ (show 2*π ≠ 0 by positivity) e)
  filter_upwards [recover (pitch F) (fun _ _ => 1) inj (fun _ _ _ => one_ne_zero)
    (fun _ _ => map_one _) many] with T h
  rintro a ⟨r,k⟩ ⟨i,j,ne,u,v⟩
  have p : ∃ level, ∀ l,
      population (pitch F) (fun _ _ => 1) (fun i => conj (a i)) (T l) = level :=
    ⟨r^2,fun l => by rw [energy F T a l,k]⟩
  exact (h _).mp p ⟨i,j,ne,by simpa using u,by simpa using v⟩

end
end ModularTime.Comparison
