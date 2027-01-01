import SliceTimeTileBudget

/-! # Operator-norm continuity from the area of the changed strip -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem line_interval (p q : ℝ) (h : p ≤ q) : μ.real (Ioc p q) ≤ q-p := by
  rw [μ,measureReal_restrict_apply measurableSet_Ioc,← Real.volume_real_Ioc_of_le h]
  exact measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

def StripBound (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ p q : ℝ, p ≤ q → square.real (u ⁻¹' Ioc p q) ≤ 2*(q-p)

theorem strip_fst : StripBound Prod.fst := by
  refine ⟨measurable_fst,?_⟩
  intro p q hp
  have he : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc p q = Ioc p q ×ˢ univ := by ext; simp
  rw [he,square,measureReal_prod_prod,line_mass,mul_comm]
  exact mul_le_mul_of_nonneg_left (line_interval p q hp) (by norm_num)

theorem strip_snd : StripBound Prod.snd := by
  refine ⟨measurable_snd,?_⟩
  intro p q hp
  have he : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioc p q = univ ×ˢ Ioc p q := by ext; simp
  rw [he,square,measureReal_prod_prod,line_mass]
  exact mul_le_mul_of_nonneg_left (line_interval p q hp) (by norm_num)

omit [CompleteSpace E] in
theorem strip_norm {B : ℝ} {f : ℝ × ℝ → Op E} {D : Set (ℝ × ℝ)}
    {L : E →L[ℂ] Tile E} (hD : MeasurableSet D) (hL : Represents (D.indicator f) L)
    (hf : ∀ᵐ z ∂square, ‖f z‖ ≤ B) :
    ‖L‖^2 ≤ square.real D * B^2 := by
  have hM : 0 ≤ square.real D * B^2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg L) hM]
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hb : ∀ᵐ z ∂square, ‖‖(L v) z‖^2‖ ≤ D.indicator (fun _ => (B * ‖v‖)^2) z := by
    filter_upwards [hL v,hf] with z he hz
    rw [he,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : z ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact pow_le_pow_left₀ (norm_nonneg (f z v)) (((f z).le_opNorm v).trans (by gcongr)) _
    · simp [indicator_of_notMem h]
  have hh := norm_integral_le_of_norm_le ((integrable_const _).indicator hD) hb
  rw [← tile_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), integral_indicator hD,
    setIntegral_const, smul_eq_mul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hM]
  exact hh.trans_eq (by ring)

omit [CompleteSpace E] in
theorem strip_step {B : ℝ} {f : ℝ × ℝ → Op E} {L : ℝ → E →L[ℂ] Tile E}
    {u : ℝ × ℝ → ℝ} (hs : StripBound u) (hf : ∀ᵐ z ∂square, ‖f z‖ ≤ B)
    (hR : 0 < R) (hL : ∀ t : ℝ, Represents
      (fun z => if u z ≤ edge a R t then f z else 0) (L t)) (hr : r ≤ t) :
    ‖L t - L r‖^2 ≤ (t-r)/(2*R)*B^2 := by
  have hp : edge a R r ≤ edge a R t :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  let D := u ⁻¹' Ioc (edge a R r) (edge a R t)
  have hD : MeasurableSet D := hs.1 measurableSet_Ioc
  have hmem : Represents (D.indicator f) (L t - L r) := by
    intro v
    rw [ContinuousLinearMap.sub_apply]
    filter_upwards [Lp.coeFn_sub (L t v) (L r v),hL r v,hL t v] with z hd h₁ h₂
    rw [hd,Pi.sub_apply,h₁,h₂]
    by_cases h : u z ≤ edge a R r
    · have he : z ∉ D := fun hz => not_lt.mpr h hz.1
      simp [h,h.trans hp,indicator_of_notMem he]
    · by_cases h' : u z ≤ edge a R t
      · have he : z ∈ D := ⟨lt_of_not_ge h,h'⟩
        simp [h,h',indicator_of_mem he]
      · have he : z ∉ D := fun hz => h' hz.2
        simp [h,h',indicator_of_notMem he]
  refine (strip_norm hD hmem hf).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine (hs.2 _ _ hp).trans_eq ?_
  unfold edge
  field_simp
  ring

omit [CompleteSpace E] in
theorem strip_modulus {B : ℝ} {f : ℝ × ℝ → Op E} {L : ℝ → E →L[ℂ] Tile E}
    {u : ℝ × ℝ → ℝ} (hs : StripBound u) (hf : ∀ᵐ z ∂square, ‖f z‖ ≤ B)
    (hR : 0 < R) (hL : ∀ t : ℝ, Represents
      (fun z => if u z ≤ edge a R t then f z else 0) (L t)) (r t : ℝ) :
    ‖L t - L r‖^2 ≤ |t-r|/(2*R)*B^2 := by
  rcases le_total r t with ht|hr
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact strip_step hs hf hR hL ht
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr)]
    refine (congrArg (fun z : ℝ => z^2) (norm_sub_rev (L t) (L r))).le.trans ?_
    exact strip_step hs hf hR hL hr

#print axioms strip_norm
#print axioms strip_modulus
end ADM.Slice.TimeTile
