import SliceTimeTileBase

/-! # Realizing bounded operator-valued fields on the time square -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem line_mass : μ.real univ = 2 := by
  simp [Measure.real, μ, Real.volume_Ioc]
  norm_num

theorem square_mass : square.real univ = 4 := by
  have h := line_mass
  unfold Measure.real at h ⊢
  rw [← univ_prod_univ, square, Measure.prod_prod, ENNReal.toReal_mul, h]
  norm_num

theorem line_mem : ∀ᵐ u ∂μ, u ∈ Ioc (-1 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem square_mem : ∀ᵐ z ∂square, z.1 ∈ Ioc (-1 : ℝ) 1 ∧ z.2 ∈ Ioc (-1 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae line_mem).and
    (Measure.quasiMeasurePreserving_snd.ae line_mem)

omit [CompleteSpace E] in
theorem tile_norm_sq (x : Tile E) : ‖x‖^2 = ∫ z, ‖x z‖^2 ∂square := by
  have he : (‖x‖^2 : ℂ) = ↑(∫ z, ‖x z‖^2 ∂square) := by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm.trans ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (x z)
  exact Complex.ofReal_injective (by push_cast; exact he)

omit [CompleteSpace E] in
theorem tile_bound {x : Tile E} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ᵐ z ∂square, ‖x z‖ ≤ C) : ‖x‖ ≤ 2*C := by
  have hl : ‖∫ z, ‖x z‖^2 ∂square‖ ≤ C^2 * square.real univ := by
    refine norm_integral_le_of_norm_le_const (hx.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  rw [← tile_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), square_mass] at hl
  nlinarith [norm_nonneg x]

omit [CompleteSpace E] in
theorem represents_realize {f : ℝ × ℝ → Op E} (hm : StronglyMeasurable f)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ᵐ z ∂square, ‖f z‖ ≤ B) :
    Represents f (realize f) ∧ ‖realize f‖ ≤ 2*B := by
  have bound (v : E) : ∀ᵐ z ∂square, ‖f z v‖ ≤ B*‖v‖ :=
    hf.mono fun z hz => ((f z).le_opNorm v).trans (by gcongr)
  have mem (v : E) : MemLp (fun z => f z v) 2 square := by
    have hc : Continuous (fun L : Op E => L v) := by fun_prop
    exact MemLp.of_bound (hc.comp_stronglyMeasurable hm).aestronglyMeasurable _ (bound v)
  let L : E →ₗ[ℂ] Tile E :=
    { toFun := fun v => (mem v).toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [(mem (v+w)).coeFn_toLp, Lp.coeFn_add ((mem v).toLp _)
          ((mem w).toLp _), (mem v).coeFn_toLp, (mem w).coeFn_toLp] with z h h' hv hw
        rw [h,h',Pi.add_apply,hv,hw,map_add]
      map_smul' := by
        intro c v
        change (mem (c • v)).toLp _ = c • (mem v).toLp _
        apply Lp.ext
        filter_upwards [(mem (c • v)).coeFn_toLp, Lp.coeFn_smul c ((mem v).toLp _),
          (mem v).coeFn_toLp] with z h h' hv
        rw [h,h',Pi.smul_apply,hv,map_smul] }
  have rep (v : E) : ⇑(L v) =ᵐ[square] fun z => f z v := (mem v).coeFn_toLp
  have bn (v : E) : ‖L v‖ ≤ 2*B*‖v‖ := by
    rw [mul_assoc]
    apply tile_bound (by positivity)
    filter_upwards [rep v, bound v] with z he hz
    rwa [he]
  let A := L.mkContinuous (2*B) bn
  have hA : Represents f A := rep
  have hex : ∃ L, Represents f L := ⟨A,hA⟩
  rw [realize,dif_pos hex,hex.choose_spec.unique hA]
  exact ⟨hA, A.opNorm_le_bound (by positivity) bn⟩

#print axioms tile_bound
#print axioms represents_realize
end ADM.Slice.TimeTile
