import GowdyBinaryComplex

/-! # Choosing between two complex predictions with one binary string

The common phase projects the line between the two predictions onto the
real axis without shortening their distance. The decision uses the
midpoint, with ties assigned to the second prediction. -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {U : ℕ → H ≃ₗᵢ[ℂ] H} {c d : ℂ}

def axis (c d : ℂ) : ℂ := (‖c-d‖ : ℂ) / (c-d)

theorem axis_unit (hcd : c ≠ d) : ‖axis c d‖ = 1 := by
  rw [axis, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcd))]

theorem axis_gap (hcd : c ≠ d) :
    (axis c d * c).re - (axis c d * d).re = ‖c-d‖ := by
  rw [← Complex.sub_re, ← mul_sub, axis, div_mul_cancel₀ _ (sub_ne_zero.mpr hcd),
    Complex.ofReal_re]

/-- This phase adjustment depends only on the two candidate predictions. -/
def aligned (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (i : ℕ) : H ≃ₗᵢ[ℂ] H where
  toFun x := axis c d • U i x
  invFun y := (U i).symm ((axis c d)⁻¹ • y)
  left_inv x := by
    have hn := norm_ne_zero_iff.mp (show ‖axis c d‖ ≠ 0 by rw [axis_unit hcd]; norm_num)
    dsimp only
    rw [inv_smul_smul₀ hn, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    have hn := norm_ne_zero_iff.mp (show ‖axis c d‖ ≠ 0 by rw [axis_unit hcd]; norm_num)
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hn]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by rw [map_smul, smul_comm]; rfl
  norm_map' x := by
    change ‖axis c d • U i x‖ = ‖x‖
    rw [norm_smul, axis_unit hcd, one_mul, LinearIsometryEquiv.norm_map]

theorem aligned_apply (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (i : ℕ) (x : H) :
    aligned hcd U i x = axis c d • U i x := rfl

theorem aligned_comm (hcd : c ≠ d) (h : ∀ i j x, U i (U j x) = U j (U i x))
    (i j : ℕ) (x : H) : aligned hcd U i (aligned hcd U j x) =
      aligned hcd U j (aligned hcd U i x) := by
  simp only [aligned_apply, map_smul, h i j]

theorem aligned_average (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x : H) :
    average (aligned hcd U) N x = axis c d • average U N x := by
  simp only [average, aligned_apply, ← Finset.smul_sum]
  exact smul_comm _ _ _

def detector (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) :
    Single.Instrument (Fin N → Bool) H := joint (aligned hcd U) N

/-- The strings selecting the first prediction. -/
def accept (c d : ℂ) (N : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun e => ((axis c d * c).re + (axis c d * d).re)/2 < read e)

def chance (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x : H) : ℝ :=
  (detector hcd U N).mass x (accept c d N)

theorem chance_bounds (hcd : c ≠ d) (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x : H) :
    0 ≤ chance hcd U N x ∧ chance hcd U N x ≤ ‖x‖^2 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  rw [← (detector hcd U N).unit x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Finite-sample bound for every set of decisions at least half the gap
away from the selected quadrature of z. -/
theorem mass_bound (hcd : c ≠ d) (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) (z : ℂ) (S : Finset (Fin N → Bool))
    (hs : ∀ e ∈ S, ‖c-d‖/2 ≤ |read e - (axis c d * z).re|) :
    (detector hcd U N).mass x S ≤
      (‖average U N x - z • x‖^2 + ‖x‖^2 / (N:ℝ)) / (‖c-d‖/2)^2 := by
  have hr : 0 < ‖c-d‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcd))
  have hb := variance_complex (aligned_comm hcd h) hN x (axis c d * z)
  rw [aligned_average, mul_smul, ← smul_sub, norm_smul, axis_unit hcd, one_mul] at hb
  rw [le_div_iff₀' (sq_pos_of_pos hr), Single.Instrument.mass, Finset.mul_sum]
  refine le_trans ?_ hb
  calc
    _ ≤ ∑ e ∈ S, (read e - (axis c d * z).re)^2 * (detector hcd U N).born x e := by
      refine Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le (hs e he) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem first_error (hcd : c ≠ d) (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) :
    ‖x‖^2 - chance hcd U N x ≤
      (‖average U N x - c • x‖^2 + ‖x‖^2 / (N:ℝ)) / (‖c-d‖/2)^2 := by
  have hu : ‖x‖^2 = ∑ e, (detector hcd U N).born x e := ((detector hcd U N).unit x).symm
  conv_lhs =>
    rw [chance, Single.Instrument.mass, hu, ← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  refine mass_bound hcd h hN x c _ ?_
  intro e he
  have hno := (Finset.mem_sdiff.mp he).2
  simp only [accept, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hno
  exact le_trans (by linarith only [axis_gap hcd, hno])
    (neg_le_abs (read e - (axis c d * c).re))

theorem second_error (hcd : c ≠ d) (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) :
    chance hcd U N x ≤
      (‖average U N x - d • x‖^2 + ‖x‖^2 / (N:ℝ)) / (‖c-d‖/2)^2 := by
  refine mass_bound hcd h hN x d (accept c d N) ?_
  intro e he
  have hy := (Finset.mem_filter.mp he).2
  exact le_trans (by linarith only [axis_gap hcd, hy])
    (le_abs_self (read e - (axis c d * d).re))

#print axioms axis
#print axioms axis_unit
#print axioms axis_gap
#print axioms aligned
#print axioms aligned_apply
#print axioms aligned_comm
#print axioms aligned_average
#print axioms detector
#print axioms accept
#print axioms chance
#print axioms chance_bounds
#print axioms mass_bound
#print axioms first_error
#print axioms second_error

end ADM.Gowdy.Binary
