import ModularTime.AreaReadSpectrum

/-! Finite angular series with an arbitrary integer origin. The origin is the
first tick covered by the outcome. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m q : ℕ}

def series (y : ℤ) (v : Fin m → E) (t : ℝ) :=
  ∑ j, harmonic (y-j.val) t • v j

theorem series_cont (y : ℤ) (v : Fin m → E) :
    Continuous (series y v) :=
  continuous_finset_sum _ fun _ _ => (harmonic_cont _).smul continuous_const

theorem cross (a b : ℤ) (p : Fin q → E) (v : Fin m → E) (t : ℝ) :
    ⟪series a p t,series b v t⟫_ℂ =
      ∑ i, ∑ j, harmonic (b-a+i.val-j.val) t * ⟪p i,v j⟫_ℂ := by
  rw [series,series,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,harmonic_conj,harmonic_add]
  congr 2
  ring

theorem series_square (y : ℤ) (v : Fin m → E) (t : ℝ) :
    (↑(‖series y v t‖^2) : ℂ) =
      ∑ i, ∑ j, harmonic (delta i j) t * ⟪v i,v j⟫_ℂ := by
  simp only [← square_self,cross,delta,sub_self,zero_add]

theorem matched (y : ℤ) (p : Fin q → E) (v : Fin m → E) :
    (∫ t, ⟪series 0 p t,series y v t⟫_ℂ ∂circle) =
      ∑ i, ∑ j, if y+i.val = (j.val:ℤ) then ⟪p i,v j⟫_ℂ else 0 := by
  simp only [cross,sub_zero]
  have hi (i : Fin q) (j : Fin m) : Integrable
      (fun t => harmonic (y+i.val-j.val) t * ⟪p i,v j⟫_ℂ) circle :=
    (circle_int (harmonic_cont _)).mul_const _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp only [integral_mul_const,harmonic_mean,sub_eq_zero,ite_mul,one_mul,zero_mul]

theorem parseval (v : Fin m → E) :
    (∫ t, ‖series 0 v t‖^2 ∂circle) = ∑ j, ‖v j‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [← square_self]
  rw [matched]
  simp only [zero_add,Int.natCast_inj,← Fin.ext_iff,sum_ite_eq,mem_univ,if_true,
    Complex.ofReal_sum,← square_self]

end ModularTime.Gowdy.HistoryReader.Angles
