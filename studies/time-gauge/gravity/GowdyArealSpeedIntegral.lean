import GowdyArealSpeedBase

/-! # The ordinary iterated energy integral for finite-energy states

Measurability in log scale follows by increasing bounded truncations.
Each truncation is the squared norm of a bounded multiplier on a fibre,
so it can be applied to the strongly measurable L² section.
-/
noncomputable section
namespace ADM.Gowdy.ArealSpeed
open History MeasureTheory Set Filter Real ArealFree ArealCovariant ArealNested
open ArealReadout (position position_ae)
open ArealFourier (fourier fourier_shift_ae)
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 820000
set_option maxRecDepth 2800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


private def trunc (N : ℝ) (y : Kin E) :=
  ∫⁻ k : ℝ, ENNReal.ofReal (min |k| N * ‖y k‖^2)

private theorem trunc_measurable (y : Packet E) {N : ℝ} (hN : 0 < N) :
    Measurable (fun l => trunc N (y l)) := by
  let c : ℝ → ℝ := fun k => √(min |k| N / N)
  let A : ℝ → E →L[ℂ] E := fun k => (c k : ℂ) • ContinuousLinearMap.id ℂ E
  have hc : Continuous c := by unfold c; fun_prop
  have ha : Continuous (fun p : ℝ × E => A p.1 p.2) := by
    change Continuous (fun p : ℝ × E => (c p.1 : ℂ) • p.2)
    fun_prop
  have hb (k : ℝ) (v : E) : ‖A k v‖ ≤ ‖v‖ := by
    change ‖(c k : ℂ) • v‖ ≤ _
    have hle : c k ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ (min_le_right _ _) hN.le)
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  let T := ArealSum.contract A ha hb
  have he (v : Kin E) : trunc N v =
      ENNReal.ofReal N * ENNReal.ofReal (‖T v‖^2) := by
    rw [norm_lintegral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ArealSum.contract_ae A ha hb v] with k hk
    change ENNReal.ofReal (min |k| N * ‖v k‖^2) =
      ENNReal.ofReal N * ENNReal.ofReal (‖ArealSum.contract A ha hb v k‖^2)
    rw [hk,← ENNReal.ofReal_mul hN.le]
    change _ = ENNReal.ofReal (N * ‖(c k : ℂ) • v k‖^2)
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow]
    rw [Real.sq_sqrt (by positivity), ← mul_assoc,mul_div_cancel₀ _ hN.ne']
  simp_rw [he]
  exact measurable_const.mul (((T.continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable y)).norm.measurable.pow_const 2).ennreal_ofReal)

omit [InnerProductSpace ℂ E] in
private theorem fibre_eq (y : Kin E) : fibre y = ⨆ n : ℕ, trunc (n+1) y := by
  let F (n : ℕ) (k : ℝ) := ENNReal.ofReal (min |k| (n+1) * ‖y k‖^2)
  have hm (n : ℕ) : Measurable (F n) := by
    exact ((((measurable_id.abs).min measurable_const).mul
      ((Lp.stronglyMeasurable y).norm.measurable.pow_const 2))).ennreal_ofReal
  have hmono : Monotone F := by
    intro m n h k
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min le_rfl (add_le_add_right (Nat.cast_le.mpr h) _)) (sq_nonneg _))
  change _ = ⨆ n, ∫⁻ k : ℝ, F n k
  rw [← lintegral_iSup hm hmono]
  apply lintegral_congr
  intro k
  apply le_antisymm
  · obtain ⟨n,hn⟩ := exists_nat_ge |k|
    exact le_iSup_of_le n (by unfold F; rw [min_eq_left (by linarith : |k| ≤ (n:ℝ)+1)])
  exact iSup_le fun _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))

theorem fibre_measurable (y : Packet E) : Measurable (fun l => fibre (y l)) := by
  simp_rw [fibre_eq]
  apply Measurable.iSup
  intro n
  exact trunc_measurable y (by positivity)

omit [InnerProductSpace ℂ E] in
theorem density_measurable (y : Kin E) : Measurable (fun k : ℝ => |k| * ‖y k‖^2) :=
  measurable_id.abs.mul ((Lp.stronglyMeasurable y).norm.measurable.pow_const 2)

omit [InnerProductSpace ℂ E] in
theorem fibre_toReal (y : Kin E) : (fibre y).toReal = ∫ k : ℝ, |k| * ‖y k‖^2 :=
  (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _)) (density_measurable y).aestronglyMeasurable).symm

omit [InnerProductSpace ℂ E] in
theorem fibre_integrable {y : Kin E} (hy : fibre y ≠ ⊤) :
    Integrable (fun k : ℝ => |k| * ‖y k‖^2) (volume : Measure ℝ) :=
  ⟨(density_measurable y).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _))).mpr (lt_top_iff_ne_top.mpr hy)⟩

theorem inner_integrable {y : Packet E} (hy : energy y ≠ ⊤) :
    ∀ᵐ l : ℝ, Integrable (fun k : ℝ => |k| * ‖y l k‖^2) (volume : Measure ℝ) :=
  (ae_lt_top (fibre_measurable y) hy).mono (fun _ h => fibre_integrable h.ne)

theorem outer_integrable {y : Packet E} (hy : energy y ≠ ⊤) :
    Integrable (fun l => ∫ k : ℝ, |k| * ‖y l k‖^2) (volume : Measure ℝ) := by
  simpa only [fibre_toReal] using
    integrable_toReal_of_lintegral_ne_top (fibre_measurable y).aemeasurable hy

theorem energy_toReal {y : Packet E} (hy : energy y ≠ ⊤) :
    (energy y).toReal = ∫ l : ℝ, ∫ k : ℝ, |k| * ‖y l k‖^2 := by
  simpa only [energy,fibre_toReal] using (integral_toReal
    (fibre_measurable y).aemeasurable (ae_lt_top (fibre_measurable y) hy)).symm

theorem mean_toReal {x : Packet E} (hx : mean x ≠ ⊤) :
    (mean x).toReal =
      (∫ l : ℝ, ∫ k : ℝ, |k| * ‖channel true x l k‖^2) +
      (∫ l : ℝ, ∫ k : ℝ, |k| * ‖channel false x l k‖^2) := by
  obtain ⟨ht,hf⟩ := ENNReal.add_ne_top.mp hx
  rw [mean,ENNReal.toReal_add ht hf,energy_toReal ht,energy_toReal hf]

#print axioms fibre_measurable
#print axioms density_measurable
#print axioms fibre_toReal
#print axioms fibre_integrable
#print axioms inner_integrable
#print axioms outer_integrable
#print axioms energy_toReal
#print axioms mean_toReal

end ADM.Gowdy.ArealSpeed
