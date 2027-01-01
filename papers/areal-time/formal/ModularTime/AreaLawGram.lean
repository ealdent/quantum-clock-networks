import ModularTime.AreaLawBlock

/-! The density is fixed by the measured Gram matrix. The choice of which interval
to report in each coordinate has no effect on it. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {m : ℕ} {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]

def entries (v : I → Fin m → E) (j k : Fin m) :=
  ∑ i, ⟪v i j,v i k⟫_ℂ

theorem density (y : I → ℤ) (v : I → Fin m → E) (t : ℝ) :
    (↑(‖columns y v t‖^2) : ℂ) =
      ∑ j, ∑ k, harmonic (delta j k) t * entries v j k := by
  rw [PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum]
  change (∑ i, (↑(‖series (y i) (v i) t‖^2) : ℂ)) = _
  simp only [series_square,entries,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem same_law {J F : Type*} [Fintype J] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {v : I → Fin m → E} {w : J → Fin m → F}
    (h : entries v = entries w) (y : I → ℤ) (z : J → ℤ) (t : ℝ) :
    ‖columns y v t‖^2 = ‖columns z w t‖^2 := by
  apply Complex.ofReal_injective
  rw [density,density,h]

theorem mean_law (y : I → ℤ) (v : I → Fin m → E) :
    (∫ t, ‖columns y v t‖^2 ∂circle) = ∑ i, ∑ j, ‖v i j‖^2 := by
  have hl (t : ℝ) : ‖columns y v t‖^2 = ∑ i, ‖series 0 (v i) t‖^2 := by
    rw [same_law (v:=v) rfl y (fun _ => 0),PiLp.norm_sq_eq_of_L2]
    rfl
  simp_rw [hl]
  rw [integral_finset_sum _ (fun i _ => circle_int ((series_cont 0 (v i)).norm.pow _))]
  exact sum_congr rfl fun _ _ => parseval _

theorem accepted_polynomial (y : I → ℤ) (v : I → Fin m → E) (q : ℕ)
    (h : 0 < hits q y v) :
    ∃ p : Fin q → Stack I E, (∑ j, ‖p j‖^2)=1 ∧
      hits q y v ≤ (∫ t, ‖series 0 p t‖*‖columns y v t‖ ∂circle)^2 := by
  let c : ℂ := ↑(√(hits q y v))⁻¹
  have hn : ‖c‖ = (√(hits q y v))⁻¹ := by
    simp [c,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine ⟨fun j => c • selected q y v j,?_,?_⟩
  · simp only [norm_smul,mul_pow,← mul_sum,selected_power,hn,inv_pow,sq_sqrt h.le,
      inv_mul_cancel₀ h.ne']
  have hf (t : ℝ) :
      series 0 (fun j => c • selected q y v j) t = c • series 0 (selected q y v) t := by
    simp only [series,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  simp only [hf,norm_smul,mul_assoc,integral_const_mul,hn,mul_pow,inv_pow,sq_sqrt h.le]
  apply (le_inv_mul_iff₀ h).mpr
  rw [← sq]
  exact pow_le_pow_left₀ h.le (affinity y v q) _

end ModularTime.Gowdy.HistoryReader.Angles
