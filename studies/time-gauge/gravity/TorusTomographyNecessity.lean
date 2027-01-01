import TorusTomographyCover

/-! # Projective return and vanishing speed obstruct uniform decoding -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {D : Submodule ℂ E} {A : Path E} {κ s l h δ : ℝ} {I : Set ℝ}
    {P : Finset (Probe D)}

theorem Resolves.noReturn (hP : Resolves A κ s I P δ) (hd : 0 < δ) :
    NoReturn A κ I := by
  rintro r hr t ht h ⟨z,hz⟩
  obtain ⟨w,_,he⟩ := hP r hr t ht
  have hu : ‖z‖ = 1 := by
    have e := A.U_norm κ r t w.x
    rw [hz,norm_smul,w.x_unit,mul_one] at e
    exact e
  have hrt : read A κ s w.p w.x t = read A κ s w.p w.x r := by
    rw [TorusRead.read,TorusRead.read,TorusRead.probability,TorusRead.probability,
      ← A.U_cocycle κ s r t,hz,inner_smul_right,norm_mul,hu,one_mul]
  rw [hrt,sub_self,abs_zero] at he
  exact (mul_pos hd (abs_pos.mpr (sub_ne_zero.mpr h.ne))).not_ge he

/-- A lower Lipschitz bound forces one of the finite probes to see at least
that much speed at each time, including both endpoints. -/
theorem Resolves.speed (hP : Resolves A κ s (Icc l h) P δ)
    (hl : l < h) {r : ℝ} (hr : r ∈ Icc l h) :
    ∃ w ∈ P, δ ≤ |deriv (read A κ s w.p w.x) r| := by
  by_contra hn
  push_neg at hn
  have he : ∀ᶠ y in 𝓝[≠] r, ∀ w ∈ P,
      |read A κ s w.p w.x y - read A κ s w.p w.x r| < δ * |y-r| := by
    apply (eventually_all_finset P).mpr
    intro w hw
    have ht := (hasDerivAt_iff_tendsto_slope.mp
      (TorusRead.read_derivative A κ s r w.p w.x).differentiableAt.hasDerivAt).abs
    filter_upwards [ht.eventually (gt_mem_nhds (hn w hw)),self_mem_nhdsWithin] with y hy hne
    change |slope (read A κ s w.p w.x) r y| < δ at hy
    rw [slope_def_field,abs_div] at hy
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show y ≠ r from hne)))).mp hy
  have outside : ∀ᶠ y in 𝓝[≠] r, y ∉ Icc l h := by
    filter_upwards [he] with y hy hmem
    obtain ⟨w,hw,h⟩ := hP y hmem r hr
    exact (hy w hw).not_ge h
  rcases hr.2.eq_or_lt with e|e
  · subst r
    obtain ⟨y,hy,hy'⟩ := ((outside.filter_mono (nhdsLT_le_nhdsNE _)).and
      (show ∀ᶠ y in 𝓝[<] h, y ∈ Ioo l h from Ioo_mem_nhdsLT hl)).exists
    exact hy (Ioo_subset_Icc_self hy')
  obtain ⟨y,hy,hy'⟩ := ((outside.filter_mono (nhdsGT_le_nhdsNE _)).and
    (show ∀ᶠ y in 𝓝[>] r, y ∈ Ioo r h from Ioo_mem_nhdsGT e)).exists
  exact hy ⟨hr.1.trans hy'.1.le,hy'.2.le⟩

theorem coupling_of_speed (A : Path E) (κ s r : ℝ) {p x : E} (hp : ‖p‖ = 1)
    (hv : deriv (read A κ s p x) r ≠ 0) :
    ∃ q : E, ‖q‖ = 1 ∧ ⟪p,q⟫_ℂ = 0 ∧ ⟪p,A.H r q⟫_ℂ ≠ 0 := by
  let y := A.U κ s r x
  have hr : read A κ s p x = read A κ r p y := by
    rw [← transport A κ s r p y]
    unfold y
    rw [A.U_inverse]
  rw [hr,(TorusRead.initial_current _ _ _ _ _).deriv] at hv
  let q := y - ⟪p,y⟫_ℂ • p
  have hq : ⟪p,q⟫_ℂ = 0 := by
    unfold q
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hp]
    simp
  have hH : (⟪p,A.H r p⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact (A.hermitian r).isSymmetric p p
  have he : ⟪p,A.H r q⟫_ℂ ≠ 0 := by
    intro he
    unfold q at he
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] at he
    apply hv
    rw [he,mul_comm ⟪p,y⟫_ℂ,mul_assoc ⟪p,A.H r p⟫_ℂ,Complex.mul_conj,Complex.im_mul_ofReal,hH,
      zero_mul,mul_zero]
  have hq0 : q ≠ 0 := fun h => he (by rw [h,map_zero,inner_zero_right])
  refine ⟨unit q,unit_norm hq0,?_,?_⟩
  · rw [unit,inner_smul_right,hq,mul_zero]
  rw [unit,map_smul,inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq0))) he

theorem Resolves.active (hP : Resolves A κ s (Icc l h) P δ) (hd : 0 < δ) (hl : l < h) :
    Active A (Icc l h) := by
  intro t ht
  obtain ⟨w,_,hw⟩ := hP.speed hl ht
  obtain ⟨q,hq,ho,hne⟩ := coupling_of_speed A κ s t w.p_unit (abs_pos.mp (hd.trans_le hw))
  exact ⟨w.p,q,w.p_unit,hq,ho,hne⟩

/-- On a nondegenerate compact interval these hypotheses are also necessary. -/
theorem criterion (A : Path E) (hD : Dense (D : Set E)) (hs : s ∈ Icc l h)
    (hl : l < h) (hk : κ ≠ 0) :
    (∃ P : Finset (Probe D), ∃ δ > 0, Resolves A κ s (Icc l h) P δ) ↔
      Active A (Icc l h) ∧ NoReturn A κ (Icc l h) := by
  constructor
  · rintro ⟨P,δ,hd,hP⟩
    exact ⟨hP.active hd hl,hP.noReturn hd⟩
  exact fun h => finite_lock A κ s hD isCompact_Icc hs hk h.1 h.2

#print axioms criterion
#print axioms Resolves.noReturn
#print axioms Resolves.speed
#print axioms coupling_of_speed
#print axioms Resolves.active

end ADM.Quantum.TorusTomography
