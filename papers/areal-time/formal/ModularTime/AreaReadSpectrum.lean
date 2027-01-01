import ModularTime.AreaReadWeight

/-! The tested density sees only the input Gram matrix, even if
the measurement has an arbitrary output multiplicity. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1300000

theorem harmonic_add (i j : ℤ) (t : ℝ) :
    harmonic i t * harmonic j t = harmonic (i+j) t := by
  simp only [harmonic,Int.cast_add,add_mul,Grid.rotate_add]

theorem harmonic_sub (i : ℤ) (t x : ℝ) :
    harmonic i (t-x) = harmonic i t * harmonic (-i) x := by
  unfold harmonic
  rw [Int.cast_neg,neg_mul,mul_sub,sub_eq_add_neg,Grid.rotate_add]

theorem harmonic_conj (i : ℤ) (t : ℝ) :
    starRingEnd ℂ (harmonic i t) = harmonic (-i) t := by
  rw [harmonic,harmonic,rotate,rotate,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def gram (v : Fin n → Fin n → E) (j k : Fin n) := ∑ i, ⟪v i j,v i k⟫_ℂ

def delta (j k : Fin n) : ℤ := (j.val:ℤ)-k.val

theorem delta_zero (j k : Fin n) : delta j k = 0 ↔ j = k := by
  rw [delta,sub_eq_zero,Int.natCast_inj,Fin.ext_iff]

theorem square_self (v : E) : ⟪v,v⟫_ℂ = ↑(‖v‖^2) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K v

theorem row_square (v : Fin n → E) (i : Fin n) (t : ℝ) :
    (↑(‖row v i t‖^2) : ℂ) =
      ∑ j, ∑ k, harmonic (delta j k) t * ⟪v j,v k⟫_ℂ := by
  rw [← square_self,row,sum_inner]
  apply sum_congr rfl
  intro j _
  rw [inner_sum]
  apply sum_congr rfl
  intro k _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,harmonic_conj,harmonic_add]
  congr 2
  unfold delta
  ring

theorem spectrum_eq (v : Fin n → Fin n → E) (t : ℝ) :
    (↑(spectrum v t) : ℂ) =
      ∑ j, ∑ k, harmonic (delta j k) t * gram v j k := by
  simp only [spectrum,Complex.ofReal_sum,row_square,gram,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem spectrum_mean (v : Fin n → Fin n → E) :
    (∫ t, spectrum v t ∂circle) = ∑ j, ∑ i, ‖v i j‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [spectrum_eq]
  have hi (j k : Fin n) : Integrable (fun t => harmonic (delta j k) t * gram v j k)
      circle := (circle_int (harmonic_cont _)).mul_const _
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hi j k),
    Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun k _ => hi j k)]
  simp only [integral_mul_const,harmonic_mean,delta_zero,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (Finset.mem_univ j),gram,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => square_self _

end ModularTime.Gowdy.HistoryReader.Read
