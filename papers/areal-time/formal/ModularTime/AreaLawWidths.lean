import ModularTime.AreaLawPrice

/-! Exact angular second moment for one, two or three allowed consecutive marks.
These identities include all correlations between the polynomial coefficients. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mass (p : Fin q → E) := ∑ i, ‖p i‖^2

def moment (p : Fin q → E) := ∫ t, t^2*‖series 0 p t‖^2 ∂circle

theorem moment_cast (p : Fin q → E) :
    (moment p : ℂ) = form (energyMatrix q) p := by
  rw [moment,expansion (by fun_prop : Continuous fun t : ℝ => t^2),angular_matrix]

theorem pair_sum (x y : E) :
    (↑(RCLike.re ⟪x,y⟫_ℂ):ℂ)*2 = ⟪x,y⟫_ℂ + ⟪y,x⟫_ℂ := by
  rw [← inner_conj_symm y x,Complex.add_conj,mul_comm]
  push_cast
  rfl

theorem one_moment (p : Fin 1 → E) : moment p = π^2/3 * mass p := by
  apply Complex.ofReal_injective
  rw [moment_cast]
  norm_num [mass,form,energyMatrix,square_self]

theorem two_moment (p : Fin 2 → E) :
    moment p = (π^2/3-2)*mass p + 2*‖p 0-p 1‖^2 := by
  apply Complex.ofReal_injective
  rw [moment_cast,norm_sub_sq (𝕜:=ℂ)]
  norm_num [mass,form,energyMatrix,Fin.sum_univ_two,delta,square_self]
  linear_combination 2*pair_sum (p 0) (p 1)

theorem three_moment (p : Fin 3 → E) :
    moment p = π^2/3*mass p - 4*(RCLike.re ⟪p 0,p 1⟫_ℂ+RCLike.re ⟪p 2,p 1⟫_ℂ) +
      RCLike.re ⟪p 0,p 2⟫_ℂ := by
  apply Complex.ofReal_injective
  rw [moment_cast]
  simp only [mass,form,energyMatrix,Fin.sum_univ_three,Fin.ext_iff]
  norm_num [delta,square_self]
  linear_combination 2*pair_sum (p 0) (p 1) + 2*pair_sum (p 2) (p 1)
    - 1/2*pair_sum (p 0) (p 2)

end ModularTime.Gowdy.HistoryReader.Angles
