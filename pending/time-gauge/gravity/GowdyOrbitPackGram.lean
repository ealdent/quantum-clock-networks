import GowdyOrbitPackBase

/-! # Exact cross inner product after one common spatial projection -/
noncomputable section
namespace ADM.Gowdy.OrbitPack
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (sin cos exp)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

theorem label_inner (r x y x' y' φ : ℝ) :
    ⟪coherent (label r x y),coherent (Label.rot φ (label r x' y'))⟫_ℂ =
      (exp (-r^2 / 4 * ((x - (cos φ * x' + sin φ * y'))^2 +
        (y - (-sin φ * x' + cos φ * y'))^2)) : ℂ) := by
  have h : Label.symp (label r x y) (Label.rot φ (label r x' y')) = 0 := by
    simp [Label.symp, Label.rot, label]
  rw [coherent_gram, h, neg_zero, zero_div, phase_zero, one_mul]
  congr 2
  simp only [Label.distanceSq, Label.rot, label]
  ring

theorem gram (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (r θ : ℝ) :
    ⟪input S X Y r,shift θ (input S X' Y' r)⟫_ℂ =
      (exp (-r^2 / 4 * distanceSq S X Y X' Y' θ) : ℂ) := by
  have hs : S ⊆ Finset.range (S.sup id + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hout (i : ℕ) (hi : S.sup id + 1 ≤ i) : i ∉ S :=
    fun hm => not_lt.mpr hi (Finset.mem_range.mp (hs hm))
  let g := fun i => ⟪coherent ((data S X Y r).val i),
    coherent (Label.rot (angles θ i) ((data S X' Y' r).val i))⟫_ℂ
  have he : (∏ i ∈ S, g i) = ∏ i ∈ Finset.range (S.sup id + 1), g i := by
    refine Finset.prod_subset hs fun i _ hi => ?_
    simp only [g, data, if_neg hi, rot_origin, inner_self_eq_norm_sq_to_K, coherent_norm]
    norm_num
  rw [input, input, shift, rotate_gen, gen, gen,
    inner_ket _ _ (N := S.sup id + 1) (fun i hi => ?_) (fun i hi => ?_)]
  · change (∏ i ∈ Finset.range (S.sup id + 1), g i) = _
    rw [← he, distanceSq, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [g, data, if_pos hi, angles, label_inner]
  · simp only [pack, data, if_neg (hout i hi), coherent_origin]
    rfl
  · simp only [pack, Operator.turn, data, if_neg (hout i hi), rot_origin, coherent_origin]
    rfl

/-- Normalizing the common-angle integral gives the orthogonal projection. -/
theorem projection_eq (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    projection S X Y r = fixed.orthogonalProjection (input S X Y r) := by
  apply ext_inner_left ℂ
  intro v
  rw [projection, inner_smul_right, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  have h : ⟪v,avgMap (input S X Y r)⟫_ℂ = (circumference:ℂ) * ⟪v.val,input S X Y r⟫_ℂ :=
    inner_projected _ _
  rw [h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr circumference_pos.ne')]

/-- No phase remains on these pure momentum data. The average is over one
angle, with the full Euclidean distance in the exponent before integration. -/
theorem cross (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (r : ℝ) :
    ⟪projection S X Y r, projection S X' Y' r⟫_ℂ =
      (((∫ θ in (0:ℝ)..circumference,
        exp (-r^2 / 4 * distanceSq S X Y X' Y' θ)) / circumference : ℝ) : ℂ) := by
  have h : ⟪input S X Y r, average (input S X' Y' r)⟫_ℂ =
      ((∫ θ in (0:ℝ)..circumference,
        exp (-r^2 / 4 * distanceSq S X Y X' Y' θ) : ℝ) : ℂ) := by
    let L := innerSL ℂ (input S X Y r)
    change L (∫ θ in (0:ℝ)..circumference, shift θ (input S X' Y' r)) = _
    rw [← L.intervalIntegral_comp_comm ((shift_continuous _).intervalIntegrable _ _),
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun θ _ => gram S X Y X' Y' r θ)
  rw [projection_eq, Submodule.inner_orthogonalProjection_eq_of_mem_right]
  change ⟪input S X Y r, (circumference:ℂ)⁻¹ • average (input S X' Y' r)⟫_ℂ = _
  rw [inner_smul_right, h, Complex.ofReal_div, div_eq_inv_mul _ (circumference:ℂ)]

theorem weight_sq (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    weight S X Y r ^ 2 = (∫ θ in (0:ℝ)..circumference,
      exp (-r^2 / 4 * distanceSq S X Y X Y θ)) / circumference := by
  have h := cross S X Y X Y r
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa only [weight, Complex.ofReal_pow] using h

#print axioms label_inner
#print axioms gram
#print axioms projection_eq
#print axioms cross
#print axioms weight_sq
end ADM.Gowdy.OrbitPack
