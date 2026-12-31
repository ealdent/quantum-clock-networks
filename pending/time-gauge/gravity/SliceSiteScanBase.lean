import SliceSiteGrid

/-! # A finite vector average with one exceptional summand -/
noncomputable section
namespace ADM.Slice.SiteGrid
open Pair LocalAction.Torus
open scoped Real
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {M k d ε : ℝ}

section Finite
variable {ι : Type*} [Fintype ι] {C : ℝ}

/-- The outside upper bound ε may be negative, and the exceptional term is
    charged only its excess over ε. -/
theorem one_outlier_real (i : ι) (f : ι → ℝ)
    (hi : f i ≤ C) (ho : ∀ p, p ≠ i → f p ≤ ε) :
    (1 / (Fintype.card ι : ℝ)) * ∑ p, f p ≤ ε + (C-ε)/(Fintype.card ι : ℝ) := by
  classical
  have hN : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
  have h (p : ι) : f p ≤ ε + if p = i then C-ε else 0 := by
    by_cases hp : p = i
    · rw [if_pos hp, hp]
      linarith only [hi]
    · rw [if_neg hp, add_zero]
      exact ho _ hp
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => h p)) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.sum_ite_eq' i (fun _ => C-ε)]
  field_simp

theorem one_outlier (i : ι) (f : ι → G)
    (hi : ‖f i‖ ≤ C) (ho : ∀ p, p ≠ i → ‖f p‖ ≤ ε) :
    ‖(1 / (Fintype.card ι : ℝ)) • ∑ p, f p‖ ≤ ε + (C-ε)/(Fintype.card ι : ℝ) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ f) (by positivity)).trans
    (one_outlier_real i (fun p => ‖f p‖) hi ho)

end Finite

/-- A scan uses the same real-linear map at each site. In particular,
    the operator inside the scan is the full commutator. -/
theorem scan_average (D : Op F →L[ℝ] G) (A : X → Op F) (B : Op F) (n : ℕ) (z : X) :
    D (average A n z * B - B * average A n z) =
      (1/(n:ℝ)^3) • ∑ p : Fin 3 → Fin n,
        D (A (z + grid n p) * B - B * A (z + grid n p)) := by
  rw [average_bracket,average,map_smul,map_sum]

theorem scan_cap (D : Op F →L[ℝ] G) (hD : ‖D‖ ≤ 1)
    (A B : Op F) (hA : ‖A‖ ≤ M) : ‖D (A * B - B * A)‖ ≤ 2*M*‖B‖ := by
  have h := D.le_of_opNorm_le hD (A*B-B*A)
  rw [one_mul] at h
  refine h.trans ((norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _)
    (norm_mul_le _ _)).trans ?_))
  rw [mul_comm ‖B‖]
  linarith only [mul_le_mul_of_nonneg_right hA (norm_nonneg B)]

#print axioms one_outlier_real
#print axioms one_outlier
#print axioms scan_average
#print axioms scan_cap
end ADM.Slice.SiteGrid
